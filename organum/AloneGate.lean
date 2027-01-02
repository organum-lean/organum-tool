/-! Follows `Gate.lean`, in a project where one AI does the work: no rules beyond the nine. -/

def main : IO Unit := Organum.PROJECT.serve [] (by simp)
