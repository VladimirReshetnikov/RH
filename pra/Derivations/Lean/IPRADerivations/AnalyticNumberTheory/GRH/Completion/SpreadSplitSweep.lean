import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitSlope

/-! A complete line of translations costs zero if the two slopes
differ. The residue of agreement is computed from the base point
and the two slopes, so no search witness is required. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open SpreadClassMass (unitPhase subst_unitPhase phase_complete phase_row_at)
open PowerResidue (res)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def affineLine (T P : PTm 2) (p i w t a b x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift p) ⟶
    inst2 T (inst2 P (Syn.shift i) (pairT (var 0) (Syn.shift w))) (Syn.shift t) ≐
      unitPhase (Syn.shift p) (rem (Syn.shift b + Syn.shift y * var 0) (Syn.shift p))
        (rem (Syn.shift a + Syn.shift x * var 0) (Syn.shift p)))

ipra_subst affineLine [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem subst_residue {m : ℕ} (σ : Fin n → PTm m) (d p b : PTm n) :
    Syn.subst σ (res d p b) = res (Syn.subst σ d) (Syn.subst σ p) (Syn.subst σ b) := by
  simp only [res,PowerResidue.inv,PowerResidue.bC,PowerResidue.bS,PowerResidue.bT,
    rem,subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,PTm.subst_pred,subst_eqb,
    gcd,subst_ex2,Bezout.subst_cur,PTm.subst_succ,PTm.subst_zero]

theorem sweep (T P : PTm 2) (p i w t a b x y : PTm n)
    (pr : Γ ⊢[PRAAx] Primes.prime p) (hx : Γ ⊢[PRAAx] lt x p) (hy : Γ ⊢[PRAAx] lt y p)
    (ne : Γ ⊢[PRAAx] neg (x ≐ y)) (h : Γ ⊢[PRAAx] affineLine T P p i w t a b x y) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (orbit T P) i p (pairT w t) ≐ qzero := by
  refine Prf.eqTrans ?_ (phase_complete p (res (delta p x y) p (delta p b a))
    (PowerResidue.res_lt pr.andE₁))
  generalize hr : res (delta p x y) p (delta p b a) = r
  ipra_qsum_congr [hj] with [pr,hx,hy,ne] using
    [Primes.prime,Syn.subst_shift,Syn.shift_subst,neg]
  simp only [← hr,subst_residue,subst_delta]
  exact (orbit_at _ _ _ _ _ _).eqTrans ((h.allOpen.wk.impE hj).eqTrans
    ((phase_point _ _ _ _ _ _ pr hx hy ne hj).eqTrans (phase_row_at _ _ _).eqSymm))

#print axioms sweep

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
