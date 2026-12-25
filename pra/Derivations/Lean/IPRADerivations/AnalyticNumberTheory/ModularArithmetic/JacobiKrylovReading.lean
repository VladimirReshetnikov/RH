import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalColumnCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovMatrix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowDetection

/-! # Evaluating Krylov columns at the unit labels of a split table

A normalized eigenrow reads T^j X as the jth power of its eigenvalue.
The first m readings give the evaluation row. A relation for the next
power therefore gives agreement on every unit row. -/

set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (power subst_power)
open RationalKrylovMatrix (krylov subst_krylov krylov_at)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt eqAt symmAt transAt rightAt scaleAt
  actsLeft_power read_product onColumns of_columns)
open RationalMetricGraph (evaluationRow subst_evaluationRow evaluation_column)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T X m H u w : PTm n}

theorem read_power (j : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (hu : Γ ⊢[PRAAx] lt u M) (unit : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] modAt q one
      (matMul (nextRow H u m) (matMul (power T m j) X m m one) one m one)
      (scaleMat (natCode (pw (pw (primitiveSeed q) (h*u)) j)) (identityMat one) one one) one one := by
  have act := ((split_at rows hu).andE₁.impE unit).andE₂
  exact transAt hq (read_product hq (actsLeft_power j hq ht act) hx)
    (scaleAt (pw (pw (primitiveSeed q) (h*u)) j) hq (normalized_at norm hu unit))

theorem read_krylov (hq : Γ ⊢[PRAAx] prime q)
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (hu : Γ ⊢[PRAAx] lt u M) (unit : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] modAt q one (matMul (nextRow H u m) (krylov T X m) one m m)
      (evaluationRow (pw (primitiveSeed q) (h*u)) m) one m := by
  apply of_columns hq
  unfold onColumns
  ipra_enter [hj] with [hq,ht,hx,rows,norm,hu,unit] using [Fermat.subst_prime,subst_integralRect,
    subst_splitRows,subst_normalized,↓Gcd.subst_gcd,subst_modAt,subst_matMul,subst_nextRow,
    subst_krylov,subst_stdCol,subst_evaluationRow,subst_primitiveSeed,pw,subst_ap2]
  ipra_scope j _ _ shifting [q,h,H,u,m,T,X]
  have col := matEq_trans (matMul_assoc (nextRow H' u' m') (krylov T' X' m')
    (stdCol m' j) one m' m' one) (matMul_congr_right _ _ _ _ (krylov_at T' X' hj))
  exact transAt hq (eqAt hq col) (transAt hq (read_power j hq ht hx rows norm hu unit)
    (eqAt hq (matEq_symm (evaluation_column (pw (primitiveSeed q') (h'*u')) hj))))

def wrapReadings (q h M w m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    modAt (Syn.shift q) one
      (matMul (evaluationRow (pw (primitiveSeed (Syn.shift q)) (Syn.shift h*var 0)) (Syn.shift m))
        (Syn.shift w) one (Syn.shift m) one)
      (scaleMat (natCode (pw (pw (primitiveSeed (Syn.shift q)) (Syn.shift h*var 0)) (Syn.shift m)))
        (identityMat one) one one) one one)

ipra_subst wrapReadings {k} [↓Gcd.subst_gcd,subst_modAt,subst_matMul,subst_evaluationRow,
  subst_scaleMat,subst_natCode,subst_identityMat,pw,subst_primitiveSeed,subst_ap2,
  Syn.subst_shift,Syn.shift_subst]

theorem wrapReadings_at (readings : Γ ⊢[PRAAx] wrapReadings q h M w m)
    (hu : Γ ⊢[PRAAx] lt u M) (unit : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] modAt q one
      (matMul (evaluationRow (pw (primitiveSeed q) (h*u)) m) w one m one)
      (scaleMat (natCode (pw (pw (primitiveSeed q) (h*u)) m)) (identityMat one) one one) one one := by
  ipra_elim readings at u with [hu,unit] using [wrapReadings,↓Gcd.subst_gcd,subst_modAt,
    subst_matMul,subst_evaluationRow,subst_scaleMat,subst_natCode,subst_identityMat,
    pw,subst_primitiveSeed,subst_ap2]

theorem wrap_agreement (hq : Γ ⊢[PRAAx] prime q)
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (hw : Γ ⊢[PRAAx] integralRect q w m one)
    (readings : Γ ⊢[PRAAx] wrapReadings q h M w m) :
    Γ ⊢[PRAAx] unitAgreement q M H (matMul (power T m m) X m m one)
      (matMul (krylov T X m) w m m one) m one := by
  unfold unitAgreement
  ipra_enter [hu,unit] with [hq,ht,hx,rows,norm,hw,readings] using [Fermat.subst_prime,
    subst_integralRect,subst_splitRows,subst_normalized,subst_wrapReadings,↓Gcd.subst_gcd,
    subst_modAt,subst_nextRow,subst_matMul,subst_power,subst_krylov]
  ipra_scope u _ Δ shifting [m,H,T,X,w]
  refine transAt hq (read_power m' hq ht hx rows norm hu unit) (symmAt hq ?_)
  have assoc := matMul_assoc (Γ := Δ) (nextRow H' u m') (krylov T' X' m') w' one m' m' one
  refine transAt hq (eqAt hq (matEq_symm assoc)) ?_
  exact transAt hq (rightAt hq (read_krylov hq ht hx rows norm hu unit) hw)
    (wrapReadings_at readings hu unit)

#print axioms read_power
#print axioms read_krylov
#print axioms subst_wrapReadings
#print axioms wrapReadings_at
#print axioms wrap_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
