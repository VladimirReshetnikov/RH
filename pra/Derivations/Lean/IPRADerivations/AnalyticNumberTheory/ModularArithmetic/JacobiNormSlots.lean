import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormSelection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSlotSelector
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueSlots

/-! # Projectors indexed by unit labels and one conjugate factor

The program needs only the cyclic generator, the conjugate matrix
and the scalar inverse trace, along with the dimensions and level.
The splitting rows witness its correctness and are not program inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Fermat (subst_prime)
open Totient (phi)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (inverse)
open ColumnFrames (projectors)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCyclicAction (copies subst_copies)
open RationalDoubleCoset (traceBasis subst_traceBasis normSelection subst_normSelection
  norm_selection subst_slotProjector)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNormRows (conjugatePair subst_conjugatePair subst_pair)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normSlotArgs (p h M T m r Q s : PTm n) :=
  pairT (pairT (pairT p h) (pairT M T)) (pairT (pairT m r) (pairT Q s))

def normSlots : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  let D := slotSelector (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)
  normSelection D (fstT d) (fstT c * sndT c) (sndT d)

ipra_subst normSlotArgs [subst_pairT]

theorem norm_slot (p h M T m r Q s i : PTm n) :
    Γ ⊢[PRAAx] inst2 normSlots i (normSlotArgs p h M T m r Q s) ≐
      normSelection (slotSelector p h M T m r i) Q (m*r) s := by
  ipra_eval! [normSlots,normSlotArgs,subst_normSelection,subst_slotSelector]

def selectionData (p h M T m H X E a C r : PTm n) :=
  prime p ⋏ le one h ⋏ pred p ≐ h*M ⋏ le m (phi M) ⋏ integerRect T m m ⋏
    integralRect p X m one ⋏ splitRows p h M T m H ⋏ normalized p M H X m ⋏
    traceBasis E a C (m*r) ⋏ inRegAlg E a (m*r) (copies T m r)

ipra_subst selectionData [subst_prime,PTm.subst_pred,phi,subst_ap2,subst_integerRect,
  subst_integralRect,subst_splitRows,subst_normalized,subst_traceBasis,subst_inRegAlg,subst_copies]

variable {p h M T m r H X E a C P Q k : PTm n} {v u err : ZT n}

theorem norm_projectors (d : Γ ⊢[PRAAx] selectionData p h M T m H X E a C r)
    (div : Γ ⊢[PRAAx] dvd p k) (pq : Γ ⊢[PRAAx] RationalNormRows.pair P Q (m*r) k)
    (cg : Γ ⊢[PRAAx] conjugatePair E a C (m*r) P Q)
    (tr : Γ ⊢[PRAAx] matEq (matAdd P Q (m*r) (m*r))
      (scaleMat (normalize v one) (identityMat (m*r)) (m*r) (m*r)) (m*r) (m*r))
    (inv : Γ ⊢[PRAAx] inverse v k u err) :
    Γ ⊢[PRAAx] projectors normSlots p E a C (m*r) m (normSlotArgs p h M T m r Q (normalize u one)) := by
  unfold projectors
  ipra_enter [hi] with [d,div,pq,cg,tr,inv] using [subst_selectionData,dvd,rem,subst_ap2,subst_pair,
    subst_conjugatePair,subst_matEq,subst_matAdd,subst_scaleMat,subst_identityMat,
    subst_normalize,inverse,ZT.subst_eq,ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat,
    subst_slotProjector,subst_inst2,subst_normSlotArgs]
  ipra_rw [norm_slot] using [subst_slotProjector]
  ipra_obtain ⟨hp,hh,level,size,it,ix,rows,norm,b,rt⟩ := d
  have sel := slot_selector hp hh level size it ix rows norm b.andE₂.andE₁.andE₁.andE₁ rt hi
  exact norm_selection hp div b pq cg tr inv sel.andE₁ sel.andE₂.andE₁ sel.andE₂.andE₂

#print axioms subst_normSlotArgs
#print axioms norm_slot
#print axioms subst_selectionData
#print axioms norm_projectors

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
