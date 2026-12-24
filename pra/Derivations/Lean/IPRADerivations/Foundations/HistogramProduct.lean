import IPRADerivations.Foundations.HistogramSupport

/-! # Grouping a product by the multiplicities of a bounded map

The factors and the map may have different parameters. At an empty
fiber the exponent is zero, so even a zero factor contributes one. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open FamilyComposition (mapFamily map_family_at)
open LeanProofs.IPRA.PairedSum (fstB sndB inst2_fstB inst2_sndB)
open LeanProofs.IPRA.Permutation (fB inst2_FS inst3_fB inst3_mB fiber_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def grouped (f g : PTm 2) := fB (fstB f) (sndB g)

theorem grouped_at (f g : PTm 2) (i J x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (grouped f g) i J (pairT x y) ≐
      pw (inst2 f i x) (count g J y i) := by
  rw [grouped,inst3_fB,inst2_fstB]
  refine congrAp2 powF ?_ (congrInst2 _ (.eqRefl _) (fst_pair _ _))
  refine Prf.eqTrans ?_ (count_eq_cnt g J y i).eqSymm
  apply sum2_congr_bounded
  ipra_enter [_hi] using [subst_pairT]
  rw [inst3_mB,inst3_mB,inst2_sndB]
  exact Common.congrEqb (congrInst2 _ (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

theorem product_count (f g : PTm 2) (N J x y : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N))) :
    Γ ⊢[PRAAx] ap2 (prodF (mapFamily f g)) J (pairT x y) ≐
      ap3 (prod2F (grouped f g)) N J (pairT x y) := by
  have range : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 (sndB g) (var 0) (Syn.shift (pairT x y))) (Syn.shift N)) := by
    ipra_enter [hi] using [subst_pairT]
    rw [inst2_sndB]
    exact lt_congr (congrInst2 _ (.eqRefl _) (snd_pair _ _)).eqSymm (.eqRefl _)
      (fit.allOpen.wk.impE hi)
  refine Prf.eqTrans ?_ (fiber_bounded (F := fstB f) range)
  apply prod_congr_bounded
  ipra_enter [_hi] using [subst_pairT]
  rw [inst2_FS,inst2_fstB,inst2_sndB]
  exact (map_family_at _ _ _ _ _).eqTrans
    (congrInst2 _ (congrInst2 _ (.eqRefl _) (snd_pair _ _)) (fst_pair _ _)).eqSymm

#print axioms grouped_at
#print axioms product_count

end LeanProofs.IPRA.Foundations.NaturalHistogram
