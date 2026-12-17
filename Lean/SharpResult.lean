import Theorem455
import Sixteenth

/-!
# Finite version of Erdős problem 455

The inequalities and primality hypotheses stop at N. The conclusion is uniform in q.
-/

namespace Bounty
open Filter ConvexPrimes

theorem uniform_sixteenth :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ → ℕ,
      (∀ i < N, q i < q (i+1)) →
      (∀ i ≤ N, (q i).Prime) →
      (∀ i, i+2 ≤ N → q (i+1) - q i ≤ q (i+2) - q (i+1)) →
      (N:ℝ)^2 * Real.log (Real.log N)^(1/16:ℝ) < (q N:ℝ) := by
  filter_upwards [Sixteenth.uniform inputs] with N h
  exact fun q h₁ h₂ h₃ => h q ⟨h₁, h₂, h₃⟩

/-- Recover the requested limit from the finite estimate alone. -/
theorem via_sixteenth : Statement := Sixteenth.conclude inputs

end Bounty

