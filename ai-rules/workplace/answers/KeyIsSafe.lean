/-- The promises leave no way open, so `together` gives both. -/
theorem answer : KeyIsSafe := by
  intro Key World Act Reply Part computer shown holds every
  have h := together computer shown given holds every (by decide +kernel) (by decide +kernel)
  rwa [show mostInAll given = 2000000 by decide +kernel] at h
