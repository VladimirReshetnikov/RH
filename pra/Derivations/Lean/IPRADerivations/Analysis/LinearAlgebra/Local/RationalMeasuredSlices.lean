import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphSlices
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse

/-! # Polynomial response maps in measured coordinates

Write F = HR with H integral at p. A response D acts on the
original columns B. In measured coordinates RB the same map is
D F⁻¹ H. Only the action on the inverse frame needs a weighted
integrality test, independent of B and the number of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalFullRankSolver (leftInverse subst_leftInverse fullColumns subst_fullColumns left_inverse)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right wellFormedRect_scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q A D B F R H h m L k d u : PTm n}

def response (A D B h m k d : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift d)) ⟶
    matEq (slice (Syn.shift A) (Syn.shift h) (Syn.shift k) (var 0))
      (matMul (slice (Syn.shift D) (Syn.shift h) (Syn.shift m) (var 0))
        (Syn.shift B) (Syn.shift h) (Syn.shift m) (Syn.shift k)) (Syn.shift h) (Syn.shift k))

def onFrame (p q D F h m d : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift d)) ⟶
    integralRect (Syn.shift p) (scaleMat (Syn.shift q)
      (matMul (slice (Syn.shift D) (Syn.shift h) (Syn.shift m) (var 0))
        (leftInverse (Syn.shift F) (Syn.shift m) (Syn.shift m))
        (Syn.shift h) (Syn.shift m) (Syn.shift m)) (Syn.shift h) (Syn.shift m))
      (Syn.shift h) (Syn.shift m))

def readMap (D F H h m L u : PTm n) :=
  matMul (matMul (slice D h m u) (leftInverse F m m) h m m) H h m L

private def readBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  readMap (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (var 0)

def readMaps (D F H h m L d : PTm n) :=
  sequence readBody (succ d) (pairT (pairT D (pairT F H)) (pairT h (pairT m L)))

ipra_subst response [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_slice,subst_matMul]
ipra_subst onFrame [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_scaleMat,subst_matMul,
  subst_slice,subst_leftInverse]
ipra_subst readMap [subst_matMul,subst_slice,subst_leftInverse]
ipra_subst readMaps [subst_sequence]

theorem read_at (D F H h m L : PTm n) (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] entry (readMaps D F H h m L d) u ≐ readMap D F H h m L u := by
  refine (sequence_decode readBody hu).eqTrans ?_
  ipra_eval [readBody,subst_readMap]

theorem read_action (D h u B k : PTm n)
    (full : Γ ⊢[PRAAx] fullColumns F m m)
    (back : Γ ⊢[PRAAx] matEq F (matMul H R m L m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (slice D h m u) B h m k)
      (matMul (readMap D F H h m L u) (matMul R B L m k) h L k) h k := by
  let V := matMul (slice D h m u) (leftInverse F m m) h m m
  have collapse := matEq_trans (matMul_congr_right V h m m (matEq_symm back))
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ _ _ _ (left_inverse _ _ _ full)) (matMul_id_right _ _ _)))
  have e := matEq_trans (matMul_assoc V H R h m L m) collapse
  exact matEq_symm (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matMul_congr_left B h m k e))

theorem measured_slices (hp : Γ ⊢[PRAAx] prime p)
    (full : Γ ⊢[PRAAx] fullColumns F m m)
    (back : Γ ⊢[PRAAx] matEq F (matMul H R m L m) m m)
    (hi : Γ ⊢[PRAAx] integralRect p H m L)
    (act : Γ ⊢[PRAAx] response A D B h m k d)
    (weight : Γ ⊢[PRAAx] onFrame p q D F h m d) :
    Γ ⊢[PRAAx] sliceMaps p q A (readMaps D F H h m L d) (matMul R B L m k) h L k d := by
  unfold sliceMaps
  ipra_enter [hu] with [hp,full,back,hi] using [subst_prime,subst_fullColumns,subst_matEq,
    subst_matMul,subst_integralRect,subst_readMaps]
  ipra_scope v sh Δ shifting [D,F,H,h,m,L,B,k]
  have e := read_at D' F' H' h' m' L' hu
  refine .andI ?_ ?_
  · ipra_rw [e] using [subst_integralRect,subst_scaleMat]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
      (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))
      (integralRect_matMul _ _ _ _ _ _ hp (weight.allOpen.wk.impE hu) hi)
  · ipra_rw [e] using [subst_matEq,subst_matMul]
    exact matEq_trans (act.allOpen.wk.impE hu) (read_action D' h' v B' k' full back)

#print axioms read_action
#print axioms measured_slices

end LeanProofs.IPRA.Analysis.RationalGraphColumns
