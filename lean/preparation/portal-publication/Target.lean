import Mathlib

def wishpool_target_prop : Prop :=
  let reachable (l height : ℕ) : Set (ℕ × ℕ) :=
    Nat.rec (motive := fun _ => Set (ℕ × ℕ))
      {p | p = (l, 1)}
      (fun _ previous =>
        {p | p ∈ previous ∨
          ∃ a ∈ previous, ∃ b ∈ previous,
            p = (a.1 + b.1, a.2 + b.2) ∨ p = (a.1 * b.1, a.2 + b.2)})
      height
  let hasComplexity (l n k : ℕ) : Prop :=
    IsLeast {leaves : ℕ | ∃ height : ℕ, (n, leaves) ∈ reachable l height} k
  ∀ l : ℕ, 0 < l → ¬ (3 ∣ l) →
    (∀ r : ℕ, 1 ≤ r → hasComplexity l ((3 * l) ^ r) (3 * r)) ∧
    (1 < l → ∀ m r : ℕ, 1 ≤ r →
      hasComplexity l (l ^ m * (3 * l) ^ r) (m + 3 * r))
