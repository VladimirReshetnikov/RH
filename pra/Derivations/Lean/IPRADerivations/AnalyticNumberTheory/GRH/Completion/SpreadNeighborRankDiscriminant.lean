import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborVolumeDescent

/-! When the ordinary determinant at rank r is D^r, a common
multiple across all ranks through H is D^H. The quotient program
reads the actual rank in the paired stage and has no class input. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadNeighborAdjugate (factor)
open SpreadNeighborDeterminantScaling (natural_mul)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r H X N : PTm n}

def rankCommon (D H : PTm 1) : PTm 1 := pw D H

def rankQuotient (D H : PTm 1) : PTm 2 :=
  let x := sndT (var 1)
  pairT (pw (inst1 D x) (monus (inst1 H x) (fstT (var 1)))) zero

theorem rank_common (D H : PTm 1) (x : PTm n) :
    inst1 (rankCommon D H) x = pw (inst1 D x) (inst1 H x) := by
  simp only [rankCommon,inst1,subst_ap2]

theorem quotient_at (D H : PTm 1) (j r x : PTm n) :
    Γ ⊢[PRAAx] factor (inst2 (rankQuotient D H) j (pairT r x)) ≐
      signed (pw (inst1 D x) (monus (inst1 H x) r)) zero := by
  have e : Γ ⊢[PRAAx] inst2 (rankQuotient D H) j (pairT r x) ≐
      pairT (pw (inst1 D x) (monus (inst1 H x) r)) zero := by
    ipra_eval [rankQuotient]
  exact signed_congr_parts e.fstE e.sndE

theorem completes (D : PTm n) (h : Γ ⊢[PRAAx] le r H) :
    Γ ⊢[PRAAx] pw D (monus H r) * pw D r ≐ pw D H :=
  (mul_comm _ _).eqTrans ((pw_add _ _ _).eqSymm.eqTrans
    (congrAp2 powF (eq_add_of_le h).eqSymm (.eqRefl _)))

theorem rank_multiple (D H : PTm 1) (j x : PTm n)
    (h : Γ ⊢[PRAAx] le r (inst1 H x))
    (v : Γ ⊢[PRAAx] scalarDet X N ≐ signed (pw (inst1 D x) r) zero) :
    Γ ⊢[PRAAx] qmul (factor (inst2 (rankQuotient D H) j (pairT r x))) (scalarDet X N) ≐
      signed (inst1 (rankCommon D H) x) zero := by
  rw [rank_common]
  exact (qmul_congr (quotient_at _ _ _ _ _) v).eqTrans ((natural_mul _ _).eqTrans
    (signed_congr_parts (completes _ h) (.eqRefl _)))

theorem rank_unramified {p : PTm n} (D H : PTm 1) (x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (good : Γ ⊢[PRAAx] neg (rem (inst1 D x) p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (inst1 (rankCommon D H) x) p ≐ zero) := by
  rw [rank_common]
  let v := pw (inst1 D x) (inst1 H x)
  have e := hp.andE₁
  have q := PowerResidue.cop_pw e (SpreadNeighborNormalize.unit_pivot hp good).andE₁ (inst1 H x)
  have a := (PowerResidue.inv_spec e q).eqTrans (Euler.rem_small e e)
  have g : Γ ⊢[PRAAx] neg (one ≐ zero) := Order.ne_symm (Common.ne_of_lt (le_refl one))
  refine .impI (g.wk.impE (a.wk.eqSymm.eqTrans ?_))
  have w : (rem v p ≐ zero) :: Γ ⊢[PRAAx] rem v p ≐ rem zero p :=
    Prf.hyp0.eqTrans (rem_zero p).eqSymm
  exact (rem_mul_congr (Common.pos_of_two_le e.wk) w (.eqRefl _)).eqTrans
    ((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _))

#print axioms rank_multiple
#print axioms rank_unramified

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
