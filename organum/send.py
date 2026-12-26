"""The way to Organum, and the only part that knows where Organum lives now: GitHub. First somebody of Organum looks at the work in private,
since what was public once can have been copied. Only then does it become public. Both times Git puts the prepared branch in a place of the
person's own, with the sign-in they already have, and the last step on GitHub is theirs."""
import os, subprocess, sys, urllib.parse, webbrowser

from . import trust
from .project import Problem, run
from .push import git

HOME, DRAFTS = "organum-lean/Organum", "organum-drafts"


def account(p):
    """The person's GitHub name now. Their tag holds the number, and the name can have changed."""
    if not trust.GITHUB.fullmatch(p.submitter): raise Problem("organum.toml: `submitter` must be your GitHub account's tag to send. `organum who YOUR_NAME` finds it")
    return trust.lookup(p.submitter)[1]


def open_to_all(url, box):
    """Whether anybody can read it: whether Git can, with no sign-in."""
    quiet = {**os.environ, "GIT_TERMINAL_PROMPT": "0", "GCM_INTERACTIVE": "never", "GIT_ASKPASS": "", "SSH_ASKPASS": ""}
    return not run(["git", "-c", "credential.helper=", "-c", "core.askPass=", "ls-remote", url], box, stdin=subprocess.DEVNULL, env=quiet).returncode


def lookers(box):
    """Who looks at work before it is public: Organum's maintainers, by their name on GitHub."""
    out = []
    for l in (box / "MAINTAINERS").read_text(encoding="utf-8").splitlines():
        if who := l.split("#")[0].strip(): out.append(trust.lookup(who)[1] if trust.GITHUB.fullmatch(who) else who)
    return out


def private(p, box):
    """The person's private place for work that nobody has looked at, and what they do once it is there."""
    if place := os.environ.get("ORGANUM_DRAFTS"): return place, "give Organum access to it"      # another repository, to try this without GitHub
    name = account(p)
    url = f"https://github.com/{name}/{DRAFTS}.git"
    if open_to_all(url, box): raise Problem(f"anybody can read https://github.com/{name}/{DRAFTS}, so nothing was sent. Make it private: https://github.com/{name}/{DRAFTS}/settings")
    return url, (f"let {' or '.join(lookers(box))} read it: press \"Add people\" on\n  https://github.com/{name}/{DRAFTS}/settings/access\n"
                 "They look at it and answer you there. If it may be public: organum push --publish")


def public(p, box):
    """The person's public copy of Organum, and the page that turns a branch of it into a pull request."""
    if copy := os.environ.get("ORGANUM_COPY"): return copy, "a test"
    name = account(p)
    url = f"https://github.com/{name}/Organum.git"
    if not open_to_all(url, box): raise Problem(f"you need a public copy of Organum in your GitHub account ({name}) first. Press \"Create fork\" here, once:\n  https://github.com/{HOME}/fork\nThen publish again")
    return url, f"https://github.com/{HOME}/compare/main...{name}:Organum:{{branch}}?expand=1&" + urllib.parse.urlencode({"title": f"Add {p.name}"})


def put(p, box, url):
    """Put the branch there. Git asks the person to sign in if it has to; nothing of that passes through here."""
    branch = git(box, "branch", "--show-current")
    if git(box, "rev-parse", "--is-shallow-repository") == "true": git(box, "fetch", "-q", "--unshallow")
    if subprocess.run(["git", "push", "-q", url, f"HEAD:refs/heads/{branch}"], cwd=box).returncode:
        why = "Git could not put it there, so nothing was sent. What Git says is above."
        raise Problem(why + (f" If you have no private place for it yet, make one here, once, and send again:\n  https://github.com/new?name={DRAFTS}&visibility=private" if url.endswith(f"/{DRAFTS}.git") else ""))
    return branch


def show(page):
    if page.startswith("https://") and sys.stdin.isatty(): webbrowser.open(page)
    return page
