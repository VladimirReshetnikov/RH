import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianPhaseProductBound

/-! A pointwise shifted correlation with two varying phases needs
only the charge for matching zero positions. The zero position of
each phase is obtained from its own linear congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint natScale)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianPositiveRealArithmetic (positive_congr)
open GaussianRationalFubini (column column_entry column_body_at)
open PowerResidue (res)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem parallel (X p : PTm 2) (J i x a b V W : PTm n)
    (ha : Γ ⊢[PRAAx] lt a J) (hb : Γ ⊢[PRAAx] lt b J)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶
      inst2 X (inst2 p (Syn.shift i) (pairT (var 0) (Syn.shift x))) (Syn.shift x) ≐
        qmul (phase (Syn.shift J) (Syn.shift a) (Syn.shift V) (var 0))
          (phase (Syn.shift J) (Syn.shift b) (Syn.shift W) (var 0)))) :
    Γ ⊢[PRAAx] column (shifts X p) i J x ≐ natScale J (qmul (phase J a V b) W) := by
  apply product_sum _ _ _ _ _ _ _ ha hb
  ipra_enter [hj] using [subst_phase,GaussianRationalHorner.subst_qmul]
  rw [← column_body_at]
  exact (column_entry _ _ _ _).eqTrans ((shift_at _ _ _ _ _).eqTrans (h.allOpen.wk.impE hj))

def along (J d u V j : PTm n) := phase J (rem u J) V (rem (d*j) J)

theorem along_at (J d u V j : PTm n) (hj : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] gcd d J ≐ one) (hi : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] along J d u V j ≐ phase J (res d J u) V j :=
  unit_phase J d u V j hj hd hi

theorem parallel_price (X p : PTm 2) (J i x d u e v V W D T A : PTm n)
    (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] gcd d J ≐ one) (he : Γ ⊢[PRAAx] gcd e J ≐ one)
    (amp : Γ ⊢[PRAAx] qmul (naturalPoint D) (qmul W V) ≐ naturalPoint T)
    (cap : Γ ⊢[PRAAx] (res e J v ≐ res d J u) ⟶ le (pred J*T) A)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶
      inst2 X (inst2 p (Syn.shift i) (pairT (var 0) (Syn.shift x))) (Syn.shift x) ≐
        qmul (along (Syn.shift J) (Syn.shift d) (Syn.shift u) (Syn.shift V) (var 0))
          (along (Syn.shift J) (Syn.shift e) (Syn.shift v) (Syn.shift W) (var 0)))) :
    Γ ⊢[PRAAx] price (J*A) D (column (shifts X p) i J x) := by
  have bound := product_price J (res d J u) (res e J v) V W D T A (le_trans Common.one_le_two hJ) amp cap
  refine positive_congr (qsub_congr (.eqRefl _) (qmul_congr (.eqRefl _) (Prf.eqSymm ?_))) bound
  apply parallel _ _ _ _ _ _ _ _ _ (PowerResidue.res_lt hJ) (PowerResidue.res_lt hJ)
  rw [shift_res,shift_res]
  ipra_enter [hj] with [hJ]
  have first := along_at _ _ (Syn.shift u) (Syn.shift V) _ hJ (Gcd.shift_coprime hd).wk hj
  have second := along_at _ _ (Syn.shift v) (Syn.shift W) _ hJ (Gcd.shift_coprime he).wk hj
  exact (h.allOpen.wk.impE hj).eqTrans (qmul_congr first second)

#print axioms parallel_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
