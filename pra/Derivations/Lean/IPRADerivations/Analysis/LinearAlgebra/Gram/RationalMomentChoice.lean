import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProgramNorms
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairRescale

/-! # Select the mixed moment according to the rank of the difference

The numerator for positive rank is the identity amount times the
level power. Its denominator is the fifth power of the base scale.
This is the largest ratio allowed by the mixed rate test. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalMatrixFamilies (PairData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H Z m P b W I L R C D X : PTm n}

def mixedSize (r : PairRow n) (x : Cut n) (H Z m P b W I : PTm n) :=
  let low := eqb r.rank zero
  let t := pw b (r.k*r.f)
  r.localSize x H Z m P (sel low (pw t (num 4)) (pw (pw b (num 5)) (r.k*r.f))) t
    (sel low (W*I) (W*(pw r.M (r.k*r.f)*I)))

theorem positive_rank_size (r : PairRow n) (x : Cut n)
    (hb : Γ ⊢[PRAAx] le one b) (ne : Γ ⊢[PRAAx] neg (r.rank ≐ zero))
    (price : Γ ⊢[PRAAx] le (pw (pw b (num 5)) (r.k*r.f)*X)
      (pw r.M (r.k*r.f)*(D*I)))
    (h : Γ ⊢[PRAAx] r.localSize x H Z m P D (pw b (r.k*r.f)) (W*X)) :
    Γ ⊢[PRAAx] r.mixedSize x H Z m P b W I := by
  have flag := eqb_of_ne ne
  dsimp only [mixedSize,localSize]
  ipra_rw [sel_zero flag,sel_zero flag] using [PairData.subst_sizeTest]
  exact PairData.rescale_size (pw_one_le (pw_one_le hb _) _)
    (le_congr (.eqRefl _) (by ipra_ring) price) h

theorem low_rank_size (r : PairRow n) (x : Cut n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le (pw b (num 5)) r.M)
    (h : Γ ⊢[PRAAx] r.localSize x H Z m P (pw (pw b (r.k*r.f)) (num 4))
      (pw b (r.k*r.f)) (W*I)) :
    Γ ⊢[PRAAx] r.mixedSize x H Z m P b W I := by
  ipra_rcases eq_or_ne r.rank zero as zeroRank | ne with [hb,hm,h]
  · have flag := eqb_of_eq zeroRank
    dsimp only [mixedSize,localSize]
    ipra_rw [sel_one flag,sel_one flag] using [PairData.subst_sizeTest]
    exact h
  apply r.positive_rank_size x hb ne _ h
  have pos := pw_one_le (pw_one_le hb (r.k*r.f)) (num 4)
  exact Common.mul_le_mul (pw_le_pw _ hm)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right I pos))

#print axioms positive_rank_size
#print axioms low_rank_size

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
