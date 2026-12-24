import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.IntegerRootMesh
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.NaturalDilationSqueeze

/-! # Comparing two counts by three integer dilations

For counts U and V at cutoffs v and cv, compare the q-fold
dilation at cv with the p-fold and (p+1)-fold dilations at v.
Only these three dilations need error bounds. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations.CloseExtrema (close)
open LeanProofs.IPRA.Foundations.IntegerRoot (bounds)

theorem compare_scaled {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}
    (c U V A B : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let q := mesh d c (U+A)
    let p := lowerScale q d c
    ∀ L M R : PTm n,
      (Γ ⊢[PRAAx] le L M) → (Γ ⊢[PRAAx] le M R) →
      (Γ ⊢[PRAAx] close (pw p d * A) L (pw p d * U)) →
      (Γ ⊢[PRAAx] close (pw q d * B) M (pw q d * V)) →
      (Γ ⊢[PRAAx] close (pw (succ p) d * A) R (pw (succ p) d * U)) →
      (Γ ⊢[PRAAx] close (c*A+B) V (c*U)) := by
  intro q p L M R lm mr left mid right
  have box := bounds (Γ := Γ) (pw q d * c) hd
  refine squeeze box.andE₁ (le_of_lt box.andE₂) (power_increment p hd)
    (fine_mesh c (U+A) hd) ?_ ?_
  · ipra_le [p,lowerScale] sl left.andE₂ + sl lm + sl mid.andE₁
  · ipra_le [p,lowerScale] sl mid.andE₂ + sl mr + sl right.andE₁

#print axioms compare_scaled

end LeanProofs.IPRA.Analysis.LatticeCount
