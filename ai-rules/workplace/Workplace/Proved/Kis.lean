import Organum.Core
import Workplace.Claims
import Workplace.Data.Promises
import Workplace.Fair
import Workplace.Model
import Workplace.Safe

/-! A result. -/

namespace Organum.Workplace.Proved.Kis

/-- The promises leave no way open, so `together` gives both. -/
theorem key_is_safe : KeyIsSafe := by
  intro Key World Act Reply Part computer shown holds every
  have h := together computer shown given holds every (by decide +kernel) (by decide +kernel)
  rwa [show mostInAll given = 2000000 by decide +kernel] at h

end Organum.Workplace.Proved.Kis
