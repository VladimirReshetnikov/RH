import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackLiftAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDotWord

/-! Rectangular matrix multiplication at arbitrary positive precision
reduces to the same finite field dot product at every live position. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims subst_residueMatrixProductDims)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates)
open Primes (prime)
open WordField (plus subst_plus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftDot (p D S H A B k i j : PTm n) :=
  packResidueVector p D (rowDot (liftPacket p D S H) (liftTensor p D H) A B k i j)
ipra_subst liftDot [subst_packResidueVector,subst_rowDot,subst_liftPacket,subst_liftTensor]

def liftMatrix (p D S H A B h k m : PTm n) :=
  residueMatrixProductDims (liftPacket p D S H) (liftTensor p D H) A B h k m
ipra_subst liftMatrix [subst_residueMatrixProductDims,subst_liftPacket,subst_liftTensor]

theorem lift_same_width {p D : PTm n} (S H X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (same : Γ ⊢[PRAAx] agrees (width (liftPacket p D S H)) X Y) :
    Γ ⊢[PRAAx] packResidueVector p D X ≐ packResidueVector p D Y := by
  have f := (lift_fields (Γ := Γ) p D S H).andE₂
  ipra_rw [f] at same using [subst_agrees]
  exact pack_same p D X Y (le_trans Common.one_le_two hp.andE₁) same

private theorem lift_zero_width {p D : PTm n} (S H X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (z : Γ ⊢[PRAAx] zeroCoordinates X (width (liftPacket p D S H))) :
    Γ ⊢[PRAAx] packResidueVector p D X ≐ zero := by
  have f := (lift_fields (Γ := Γ) p D S H).andE₂
  ipra_rw [f] at z using [subst_zeroCoordinates]
  exact pack_zero_of_coordinates p D X (le_trans Common.one_le_two hp.andE₁) z

private theorem lift_dot_next (p D S H A B k i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] liftDot p D S H A B (succ k) i j ≐
      plus p D (liftDot p D S H A B k i j) (times p D (fieldCell p D A i k) (fieldCell p D B k j)) := by
  let P := liftPacket p D S H
  let C := liftTensor p D H
  let X := rowDot P C A B k i j
  let Y := factor P C A B i j k
  have step : Γ ⊢[PRAAx] agrees (width P) (rowDot P C A B (succ k) i j)
      (sumVector (modulus P) (width P) X Y) := by
    dsimp only [P,C,X,Y]
    unfold agrees
    ipra_enter [hl] with [hp] using [Fermat.subst_prime,subst_rowDot,subst_liftPacket,
      subst_liftTensor,subst_factor,subst_sumVector,modulus,width]
    ipra_scope l sh Δ shifting [p,D,S,H,A,B,k,i,j]
    exact dot_next _ _ A' B' k' i' j' l (lift_positive p' D' S' H' hp) hl
  refine (lift_same_width S H _ _ hp step).eqTrans ((pack_lift_add p D S H X Y hp hD).eqTrans ?_)
  have e := pack_product_lift p D S H (cell A i k) (cell B k j) hp hD
  ipra_rw [e] using [subst_plus]

theorem field_lift_dot (p D S H A B k i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] liftDot p D S H A B k i j ≐ fieldDot p D S A B k i j := by
  ipra_induct k using [subst_liftDot,subst_fieldDot]
  · exact (lift_zero_width S H _ hp (dot_zero _ _ _ _ _ _)).eqTrans
      (field_dot_zero p D S A B i j hp).eqSymm
  · ipra_step [ih] with [hp,hD] using [Fermat.subst_prime,subst_liftDot,subst_fieldDot]
    ipra_scope r sh Δ shifting [p,D,S,H,A,B,i,j]
    refine (lift_dot_next p' D' S' H' A' B' r i' j' hp hD).eqTrans ?_
    refine .eqTrans ?_ (field_dot_next p' D' S' A' B' r i' j' hp hD).eqSymm
    ipra_rw [ih] using [subst_plus]

theorem field_lift_matrix (p D S H A B h k m i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] fieldCell p D (liftMatrix p D S H A B h k m) i j ≐ fieldDot p D S A B k i j :=
  (lift_same_width S H _ _ hp (dot_dims _ _ A B h k m i j hi hj)).eqTrans
    (field_lift_dot p D S H A B k i j hp hD)

#print axioms lift_same_width
#print axioms field_lift_dot
#print axioms field_lift_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
