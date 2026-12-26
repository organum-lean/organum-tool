---
name: certify
description: Read a challenge and say that its Lean asks for what you meant. Only you can type this.
argument-hint: NAME
disable-model-invocation: true
---
This command is meant to be stopped before it reaches you, so something is wrong: the plugin's hook didn't run. Nothing was certified. Don't certify anything. Tell the person to update the tool (`organum-claude` must be installed), or to run `organum certify $ARGUMENTS` in a terminal of their own.
