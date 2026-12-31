import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLevel

/-! # Packing the data for each transformed slot

The parameter program for slot j reads the conductor, the quadratic
constant, the common modulus and the data for the whole array. The
transformed slot has the same length as the original slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
  (rank subst_rank splitArgs splitReal splitImag subst_differentMatrix)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator (subst_selectedArgs)
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open GRH.CyclotomicExactDegree (cyclotomic_degree_phi)
open GRH.CyclotomicProgramTable (subst_cyclotomicDegree)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mixedData (T P K x : PTm n) := pairVector 3 ![T,P,K,x]
def mixedBody : PTm 5 :=
  splitArgs (pred (var 2)) (var 1) (var 3) (pairT (var 0) (var 4))
def mixedRow : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) mixedBody

ipra_subst mixedData [pairVector,Matrix.cons_val_zero,Matrix.cons_val_succ,subst_pairT]

theorem mixed_row_at (T P K x j : PTm n) :
    Γ ⊢[PRAAx] inst2 mixedRow j (mixedData T P K x) ≐
      splitArgs (pred P) T K (pairT j x) := by
  have e := subst_pairVector_eq (Γ := Γ) (k := 3) mixedBody j ![T,P,K,x]
  change Γ ⊢[PRAAx] inst2 mixedRow j (mixedData T P K x) ≐ Syn.subst ![j,T,P,K,x] mixedBody at e
  simp only [mixedBody,splitArgs,subst_selectedArgs,subst_rank,subst_differentMatrix,
    PTm.subst_pred,subst_pairT,Syn.subst_var,Matrix.cons_val_zero] at e
  exact e

theorem rank_phi (P : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rank (pred P) ≐ phi P := by
  unfold rank
  ipra_rw [← Common.pos_of_one_le hp] using [subst_cyclotomicDegree]
  exact cyclotomic_degree_phi P hp

theorem mixed_row (f g : ZB) (T P K x j : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] Fm.iff
      (levelAt (splitReal f g) (splitImag f g) (phi P) T K
        (inst2 mixedRow j (mixedData T P K x)) η.re η.im)
      (mixedAt f g (pred P) T K (pairT j x) η.re η.im) := by
  ipra_rw [mixed_row_at T P K x j,← rank_phi P hp] using [Fm.iff,subst_levelAt]
  exact .iffRefl _

theorem row_criterion (f g : ZB) (T P D l x j : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one)
    (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff
      (levelAt (splitReal f g) (splitImag f g) (phi P) T (P*D)
        (inst2 mixedRow j (mixedData T P (P*D) x)) η.re η.im)
      (localConditions f g T P l (pairT j x) ⋏
        levelAt f g (phi P) T D (pairT j x) η.re η.im) :=
  (mixed_row f g T P _ x j η hp).iffTrans (level_slot f g T P D l _ η hp hd hn hc ht)

#print axioms mixed_row_at
#print axioms rank_phi
#print axioms mixed_row
#print axioms row_criterion

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
