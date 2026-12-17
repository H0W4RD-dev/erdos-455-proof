import Core455
import OAI.NumberTheory.DirichletL.Nonvanishing

namespace Bounty

theorem inputs : LogEst.Input where
  free := OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re
  logarithm := OAI.SevenEighths.LogarithmicControl.exists_holomorphic_log
  bc := OAI.SevenEighths.LogarithmicControl.borel_caratheodory_closedBall
  power := OAI.SevenEighths.LogarithmicControl.three_circles_power_bound

theorem target :
    True ↔
    ∀ (q : ℕ → ℕ), StrictMono q →
      (∀ n, Nat.Prime (q n) ∧ q (n+2) - q (n+1) ≥ q (n+1) - q n) →
      Filter.Tendsto (fun n => (q n : ℝ) / (n:ℝ)^2) Filter.atTop Filter.atTop :=
  Symbol.conclusion inputs

end Bounty
