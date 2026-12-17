import Core455

/-!
# Extending finite convex prime sequences

Beyond the last prescribed term choose a prime strictly above the linear extrapolation.
-/

namespace Bounty

open ConvexPrimes
namespace Extend

noncomputable section
open Classical

def next (m : ℕ) : ℕ := (Nat.exists_infinite_primes m).choose

theorem next_spec (m : ℕ) : m ≤ next m ∧ (next m).Prime :=
  (Nat.exists_infinite_primes m).choose_spec

def path (q : ℕ → ℕ) (N : ℕ) : ℕ → ℕ
  | 0 => q 0
  | 1 => q 1
  | n+2 => if n+2 ≤ N then q (n+2)
      else next (path q N (n+1) + (path q N (n+1) - path q N n) + 1)

variable {q : ℕ → ℕ} {N : ℕ}

theorem agree {i : ℕ} (hi : i ≤ N) : path q N i = q i := by
  match i with
  | 0 | 1 => rfl
  | n+2 => rw [path,ite_eq_left hi]

theorem beyond {n : ℕ} (hn : ¬ n+2 ≤ N) :
    path q N (n+1) + gap (path q N) n + 1 ≤ path q N (n+2) ∧
      (path q N (n+2)).Prime := by
  rw [path, ite_eq_right hn]
  exact next_spec _

theorem valid (h : ValidThrough q N) (hN : 1 ≤ N) : Valid (path q N) := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro i
    by_cases hi : i+1 ≤ N
    · rw [agree hi, agree (by omega : i ≤ N)]
      exact h.1 i hi
    · cases i with
      | zero => omega
      | succ n =>
        have hp := (beyond (q := q) (n := n) hi).1
        change path q N (n+1) < path q N (n+2)
        omega
  intro i
  constructor
  · by_cases hi : i ≤ N
    · rw [agree hi]
      exact h.2.1 _ hi
    · match i with
      | 0 | 1 => omega
      | n+2 => exact (beyond hi).2
  · by_cases hi : i+2 ≤ N
    · unfold gap
      rw [agree hi, agree (by omega : i+1 ≤ N), agree (by omega : i ≤ N)]
      exact h.2.2 _ hi
    · have hp := (beyond (q := q) hi).1
      change gap (path q N) i ≤ path q N (i+2) - path q N (i+1)
      omega

end

end Extend
end Bounty
