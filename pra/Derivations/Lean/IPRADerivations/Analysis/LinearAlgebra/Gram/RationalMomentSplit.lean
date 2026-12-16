import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentChoice

/-! # The same moment tests on both sides of the gauge comparison

For a mixed pair the zero rank case forces the term to vanish.
This condition is unnecessary for the diagonal estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1010000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalMatrixFamilies (PairData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H Z m P b W I L R C D X : PTm n}

def pairSize (r : PairRow n) (x : Cut n) (H Z m P b W I R L : PTm n) :=
  ((r.rank ≐ zero ⟶ x.term ≐ zero) ⟶ r.mixedSize x H Z m P b W I) ⋏
  r.localSize x H Z m P L (pw b (r.k*r.f)) (W*(R*(m*m)))

theorem minor_sizes (r : PairRow n) (x : Cut n)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le (pw b (num 5)) r.M)
    (hl : Γ ⊢[PRAAx] le one L)
    (count : Γ ⊢[PRAAx] le (P*C) I)
    (space : Γ ⊢[PRAAx] le (L*I) (R*(m*m)))
    (h : Γ ⊢[PRAAx] r.localSize x H Z m P (pw (pw b (r.k*r.f)) (num 4))
      (pw b (r.k*r.f)) (W*(P*C))) :
    Γ ⊢[PRAAx] r.pairSize x H Z m P b W I R L := by
  have hv := pw_one_le (pw_one_le hb (r.k*r.f)) (num 4)
  have low := PairData.rescale_size hv (mul_le_mul_left _ count) h
  have paid := le_trans space (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hv))
  exact .andI (.impI (r.low_rank_size x hb hm low).wk) (PairData.rescale_size hl paid low)

theorem open_sizes (r : PairRow n) (x : Cut n)
    (hb : Γ ⊢[PRAAx] le one b)
    (price : Γ ⊢[PRAAx] le (pw (pw b (num 5)) (r.k*r.f)*X)
      (pw r.M (r.k*r.f)*(D*I)))
    (large : Γ ⊢[PRAAx] lt (pw r.N r.f*x.minor) x.term)
    (h : Γ ⊢[PRAAx] r.localSize x H Z m P D (pw b (r.k*r.f)) (W*X) ⋏
      r.localSize x H Z m P L (pw b (r.k*r.f)) (W*(R*(m*m)))) :
    Γ ⊢[PRAAx] r.pairSize x H Z m P b W I R L := by
  refine .andI ?_ h.andE₂
  ipra_enter [off] with [hb,h,price,large]
  refine r.positive_rank_size x hb ?_ price h.andE₁
  ipra_enter [same] with [off,large]
  exact le_lt_absurd _ (le_congr (off.impE same).eqSymm (.eqRefl _) (zero_le _)) large

theorem pair_size (r : PairRow n) (x : Cut n)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le (pw b (num 5)) r.M)
    (hl : Γ ⊢[PRAAx] le one L)
    (count : Γ ⊢[PRAAx] le (P*C) I)
    (space : Γ ⊢[PRAAx] le (L*I) (R*(m*m)))
    (price : Γ ⊢[PRAAx] le (pw (pw b (num 5)) (r.k*r.f)*X)
      (pw r.M (r.k*r.f)*(D*I)))
    (big : Γ ⊢[PRAAx] lt (pw r.N r.f*x.minor) x.term ⟶
      r.localSize x H Z m P D (pw b (r.k*r.f)) (W*X) ⋏
      r.localSize x H Z m P L (pw b (r.k*r.f)) (W*(R*(m*m))))
    (small : Γ ⊢[PRAAx] le x.term (pw r.N r.f*x.minor) ⟶
      r.localSize x H Z m P (pw (pw b (r.k*r.f)) (num 4)) (pw b (r.k*r.f)) (W*(P*C))) :
    Γ ⊢[PRAAx] r.pairSize x H Z m P b W I R L :=
  .orE (lt_or_le _ _) (r.open_sizes x hb.wk price.wk Prf.hyp0 (big.wk.impE Prf.hyp0))
    (r.minor_sizes x hb.wk hm.wk hl.wk count.wk space.wk (small.wk.impE Prf.hyp0))

#print axioms pair_size

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
