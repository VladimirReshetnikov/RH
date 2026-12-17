import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedBudget
import IPRADerivations.Core.EvalTactics

/-! # Changing the measurement of a translated family

If each measurement can be recovered from the other by an integral
map at the prime, the new action is given by `(A Dᵢ) B`. The two maps
need only recover the measurements on the given columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readoutData (A B L b z : PTm n) :=
  pairT (pairT A B) (pairT (pairT L b) z)

def readoutBody (D : PTm 2) : PTm 2 :=
  let maps := fstT (var 1)
  let data := sndT (var 1)
  let L := fstT (fstT data)
  let b := sndT (fstT data)
  let V := inst2 D (var 0) (sndT data)
  matMul (matMul (fstT maps) V L b b) (sndT maps) L b L

ipra_subst readoutData

theorem readout_at (D : PTm 2) (A B L b z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (readoutBody D) i (readoutData A B L b z) ≐
      matMul (matMul A (inst2 D i z) L b b) B L b L := by
  ipra_eval [readoutBody,readoutData,subst_matMul,subst_inst2]
  change Γ ⊢[PRAAx] matMul (matMul A (inst2 D i (sndT (sndT (readoutData A B L b z)))) L b b) B L b L ≐ _
  have arg : Γ ⊢[PRAAx] sndT (sndT (readoutData A B L b z)) ≐ z := by ipra_eval [readoutData]
  ipra_rw [arg] using [subst_matMul,subst_inst2]

variable {U D : PTm 2} {p H R A B L b m N y z : PTm n}

theorem readout_intertwine {V T : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul H V b m m) (matMul T H b b m) b m)
    (r : Γ ⊢[PRAAx] matEq R (matMul A H L b m) L m)
    (t : Γ ⊢[PRAAx] matEq H (matMul B R b L m) b m) :
    Γ ⊢[PRAAx] matEq (matMul R V L m m)
      (matMul (matMul (matMul A T L b b) B L b L) R L L m) L m := by
  have first := matEq_trans (matMul_congr_left V L m m r) (matMul_assoc A H V L b m m)
  have mid := matEq_trans (matMul_congr_right A L b m h) (matEq_symm (matMul_assoc A T H L b b m))
  have last := matEq_trans (matMul_congr_right (matMul A T L b b) L b m t)
    (matEq_symm (matMul_assoc (matMul A T L b b) B R L b L m))
  exact matEq_trans first (matEq_trans mid last)

theorem integralTranslates_readout (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralTranslates U D p H b m N y z)
    (r : Γ ⊢[PRAAx] matEq R (matMul A H L b m) L m)
    (t : Γ ⊢[PRAAx] matEq H (matMul B R b L m) b m)
    (ha : Γ ⊢[PRAAx] integralRect p A L b) (hb : Γ ⊢[PRAAx] integralRect p B b L) :
    Γ ⊢[PRAAx] integralTranslates U (readoutBody D) p R L m N y (readoutData A B L b z) := by
  ipra_enter [hi] with [hp,r,t,ha,hb] using
    [subst_prime,subst_matEq,subst_matMul,subst_integralRect,subst_inst2,subst_readoutData]
  ipra_scope i sh Δ shifting [A,B,L,b,z]
  have action := h.allOpen.wk.impE hi
  have e := readout_at (Γ := Δ) D A' B' L' b' z' i
  refine .andI ?_ ?_
  · ipra_rw [e] using [subst_matEq,subst_matMul]
    exact readout_intertwine action.andE₁ r t
  · exact integralRect_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _)
      (integralRect_matMul _ _ _ _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp ha action.andE₂) hb)

theorem integralTranslates_congr (eq : Γ ⊢[PRAAx] matEq H R L m)
    (h : Γ ⊢[PRAAx] integralTranslates U D p H L m N y z) :
    Γ ⊢[PRAAx] integralTranslates U D p R L m N y z := by
  ipra_enter [hi] with [eq] using [subst_matEq,subst_matMul,subst_integralRect,subst_inst2]
  ipra_scope i sh Δ shifting [L,m,y,z]
  have action := h.allOpen.wk.impE hi
  refine .andI ?_ action.andE₂
  exact matEq_trans (matMul_congr_left (inst2 U i y') L' m' m' (matEq_symm eq))
    (matEq_trans action.andE₁ (matMul_congr_right (inst2 D i z') L' L' m' eq))

#print axioms integralTranslates_readout
#print axioms integralTranslates_congr

end LeanProofs.IPRA.Analysis.RationalLocalClearing
