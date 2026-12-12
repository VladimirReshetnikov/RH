import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassScalarSum
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! Compute the scalar orbit sum from the individual entries
of the conjugated trace. Over a prime field the phase only
needs to be a residue. Its unit test follows from primality. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open GaussianRationalHorner (qzero)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column)
open SpreadClassPairing (orbit orbit_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_cases {J u : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime J)
    (hu : Γ ⊢[PRAAx] lt u J) :
    Γ ⊢[PRAAx] u ≐ zero ⋎ gcd u J ≐ one := by
  ipra_cases (zero_or_succ u) as [z,pos] with [hp,hu]
  · exact .orI₁ z
  · refine .orI₂ (gcd_comm_one pos (gcd_prime hp ?_))
    refine .impI ?_
    have e := prime_eq_succ_pred hp
    exact lt_irrefl J _ (lt_of_le_of_lt (le_congr e.wk.eqSymm (.eqRefl _)
      (dvd_le (dvd_congr_left e.wk Prf.hyp0) pos.wk)) hu.wk)

def sampleAt (Y p r : PTm 2) (G x y i j : PTm n) :=
  let g := inst2 r j (pairT (args G x y) y)
  inst2 Y (inst2 p i (pairT g (pairT x y))) y

ipra_subst sampleAt

theorem sample_at (Y p r : PTm 2) (G x y i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (orbit Y (pick (repack p) r)) j i
      (pairT (args G x y) y) ≐ sampleAt Y p r G x y i j := by
  refine (orbit_at _ _ _ _ _ _).eqTrans ?_
  exact congrInst2 Y ((pick_at _ _ _ _ _).eqTrans (repack_at _ _ _ _ _ _ _)) (.eqRefl _)

theorem unsupported (Y p r : PTm 2) (G J x y i u : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (pred J)) ⟶
      sampleAt Y p r (Syn.shift G) (Syn.shift x) (Syn.shift y) (Syn.shift i) (var 0) ≐ qzero)) :
    Γ ⊢[PRAAx] readPhase J u (torusSum Y p r G J x y i) qzero := by
  refine .orI₁ (.andI ?_ (.eqRefl _))
  unfold torusSum column
  ipra_qsum_zero [hj] using [subst_args]
  have rows := h.allOpen
  simp only [Syn.shift,PTm.subst_pred] at rows
  exact (sample_at _ _ _ _ _ _ _ _).eqTrans (rows.wk.impE hj)

theorem supported (Y p r Z : PTm 2) (d q : PTm 1) (G x y i z : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 q z))
    (hu : Γ ⊢[PRAAx] lt (inst1 d z) (inst1 q z))
    (h0 : Γ ⊢[PRAAx] inst2 Z zero z ≐ naturalPoint one)
    (hz : Γ ⊢[PRAAx] sum Z (inst1 q z) z ≐ qzero)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (pred (inst1 q z))) ⟶
      sampleAt Y p r (Syn.shift G) (Syn.shift x) (Syn.shift y) (Syn.shift i) (var 0) ≐
        inst2 Z (rem (Syn.shift (inst1 d z) * succ (var 0)) (Syn.shift (inst1 q z))) (Syn.shift z))) :
    Γ ⊢[PRAAx] readPhase (inst1 q z) (inst1 d z) (torusSum Y p r G (inst1 q z) x y i)
      (unitPhase (inst1 q z) zero (inst1 d z)) := by
  refine .orI₂ (.andI ?_ (.eqRefl _))
  refine Prf.eqTrans (qadd_congr (.eqRefl _) ?_)
    (scalar_tail Z d q z hp.andE₁ (residue_cases hp hu) h0 hz)
  unfold torusSum column
  ipra_qsum_congr [hj] using [subst_args,subst_inst1]
  have rows := h.allOpen
  simp only [Syn.shift,PTm.subst_pred,subst_inst1] at rows
  exact (sample_at _ _ _ _ _ _ _ _).eqTrans (rows.wk.impE hj)

#print axioms supported
#print axioms unsupported

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
