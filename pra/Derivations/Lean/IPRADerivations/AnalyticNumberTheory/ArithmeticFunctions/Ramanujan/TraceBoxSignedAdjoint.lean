import IPRADerivations.Algebra.QuadraticSignatureWeights
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMovedAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicOperatorAdjoint
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslatedDigit

/-! # The signed adjoint for the translated trace form

For an input slot (r,s), moving the two translations across the
pairing contributes the product of the r-th and s-th signs.
The identity holds before taking any remainders. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (operator operatorArgs frameArgs diagonalArgs moved movedInverse order_field target_field
    source_field diagonal_parameter targetField sourceField moved_tile_adjoint frameAdjoint
    operator_adjoint)
open LeanProofs.IPRA.QBody
  (slotSigns slot_signs_at signature signature_signs sign_at sign_reverse slotArgs
    integerMatrix tileAdjoint tileAdjoints tileAdjointRow subst_tileAdjoint adjoint_of_tiles
    qt_trans qt_symm qt_scale_eq qt_scale_one congr_of_eq)
open ModularArithmetic.PrimePowerCRT (part_positive)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def positiveBlocks := integerMatrix (ZB.weightedBlocks traceKernel (ZB.ofNat one))

def positiveArgs (P : PTm n) := ZB.blockParams (phi P) P zero

theorem signed_tile (f g : PTm 2) (X Y : QBody) (T P U V a K x p d i j r s h k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V)
    (hr : Γ ⊢[PRAAx] lt r U) (hs : Γ ⊢[PRAAx] lt s V)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    let y := translatedFrame T P U V a K x
    let z := pairT p (operatorArgs T P U V y)
    Γ ⊢[PRAAx] tileAdjoint
      (operator (movedInverse f X targetField sourceField) (moved g Y sourceField targetField))
      (operator (moved f X targetField sourceField) (movedInverse g Y sourceField targetField))
      traceKernel traceKernel (ZB.ofNat one) (slotSigns f g) (-ZT.ofNat T) (ZT.ofNat one)
      d (phi P) z z P P zero (pairT V y) (r*V+s) (i*V+j) h k := by
  intro y z
  have ht := diagonal_parameter (Γ := Γ) T P U V a K x zero
  have ho := order_field (Γ := Γ) P U V (diagonalArgs T a K x)
  have hu := target_field (Γ := Γ) P U V (diagonalArgs T a K x)
  have hv := source_field (Γ := Γ) P U V (diagonalArgs T a K x)
  have left := moved_tile_adjoint f targetField sourceField X T P U V y p i r ht ho hu hv hp hi hr
  have right := moved_tile_adjoint g sourceField targetField Y T P V U y p j s ht ho hv hu hp hj hs
  have e := sign_at (signature f) U y r (signature_signs _ _ _) hr
  have rev := sign_reverse _ _ traceKernel _ _ _ _ _ _ _ (symmetric _ _ hp) e left
  have c := operator_adjoint _ _ _ _ (integerMatrix traceKernel) _ _ T P U V y p P i j r s h k
    hp hi hj hr hs hh hk rev right
  have oneVal : (ZB.ofNat one).val (i*V+j) (zero : PTm n) = ZT.ofNat one := by
    simp only [ZB.ofNat,ZB.val,inst2,one,PTm.subst_succ,PTm.subst_zero,ZT.ofNat]
  unfold tileAdjoint
  rw [oneVal]
  exact congr_of_eq hd (qt_trans (qt_scale_one _)
    (qt_trans c (qt_symm (qt_scale_eq _ (slot_signs_at f g V y r s hs)))))

theorem signed_frame_adjoint (f g : PTm 2) (X Y : QBody) (T P U V a K x p d : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) :
    let y := translatedFrame T P U V a K x
    Γ ⊢[PRAAx] frameAdjoint (moved f X targetField sourceField)
      (movedInverse f X targetField sourceField) (moved g Y sourceField targetField)
      (movedInverse g Y sourceField targetField) positiveBlocks
      (integerMatrix (ZB.weightedBlocks traceKernel (slotSigns f g))) T P U V y d p (positiveArgs P)
      (ZB.blockParams (phi P) P (pairT V y)) := by
  intro y
  let z := pairT p (operatorArgs T P U V y)
  refine adjoint_of_tiles _ _ traceKernel traceKernel (ZB.ofNat one) (slotSigns f g)
    (-ZT.ofNat T) (ZT.ofNat one) d (U*V) (phi P) z z P P zero (pairT V y) hd ?_
  unfold tileAdjoints tileAdjointRow
  ipra_enter [hu,hv] with [hp,hd] using [z,y,translatedFrame,diagonalArgs,frameArgs,operatorArgs,
    slotArgs,phi,subst_pairT,liftZ,ZT.subst_neg,ZT.subst_ofNat,quo,rem,subst_ap2]
  ipra_scope [u,v] sh Δ shifting [T,P,U,V,a,K,x,p,d]
  have r := ZB.rowMajor_index (U'*V') (phi P') u hu
  have i := ZB.rowMajor_index (U'*V') (phi P') v hv
  have rs := ZB.rowMajor_index U' V' (quo u (phi P')) r.andE₁
  have ij := ZB.rowMajor_index U' V' (quo v (phi P')) i.andE₁
  ipra_rw [rs.andE₂.andE₂,ij.andE₂.andE₂] using [subst_tileAdjoint]
  exact signed_tile f g X Y T' P' U' V' a' K' x' p' d' _ _ _ _ _ _ hp hd
    ij.andE₁ ij.andE₂.andE₁ rs.andE₁ rs.andE₂.andE₁ r.andE₂.andE₁ i.andE₂.andE₁

theorem translated_adjoints (f g : PTm 2) (X Y : QBody) (T P U V a K x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] translatedAdjoints f g X Y positiveBlocks (slotSigns f g)
      T P U V a K x (positiveArgs P) (pairT V (translatedFrame T P U V a K x)) := by
  unfold translatedAdjoints signedAdjoints adjointParts
  ipra_enter [_hb,hr] with [hp] using [positiveArgs,translatedFrame,frameArgs,diagonalArgs,
    subst_pairT,ZB.subst_blockParams,phi]
  ipra_scope p sh Δ
  exact signed_frame_adjoint f g X Y (sh T) (sh P) (sh U) (sh V) (sh a) (sh K) (sh x)
    p _ hp (part_positive _ _ hr)

#print axioms signed_tile
#print axioms signed_frame_adjoint
#print axioms translated_adjoints

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
