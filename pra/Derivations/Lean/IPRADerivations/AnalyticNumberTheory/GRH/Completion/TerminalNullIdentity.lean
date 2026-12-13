import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFrame
import IPRADerivations.Core.SumTactics

/-! A coordinate form may occur at any slot of a rectangular test
matrix. Evaluation at this slot reads the indicated entry of the row,
reduced in the prescribed residue field. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotBody dotData dot_body_at carryDotSum)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector zeroVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueMatrixIdentity (residueIdentity residue_identity_cell_at)
open HeckeColengthResidueMatrixProduct (residue_matrix_product_rect_at)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def identityColumn (P A h j t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift h) ⟶ cell (Syn.shift A) (var 0) (Syn.shift j) ≐
    cell (residueIdentity (Syn.shift P) (Syn.shift h)) (var 0) (Syn.shift t))

ipra_subst identityColumn [Syn.subst_shift,Syn.shift_subst]

theorem identity_column_at (P A h j t s : PTm n)
    (col : Γ ⊢[PRAAx] identityColumn P A h j t) (hs : Γ ⊢[PRAAx] lt s h) :
    Γ ⊢[PRAAx] cell A s j ≐ cell (residueIdentity P h) s t := by
  ipra_elim col at s with [hs] using [identityColumn]

private theorem coordinate_dot (p D S g A h i j t s l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (ht : Γ ⊢[PRAAx] lt t h) (hs : Γ ⊢[PRAAx] lt s h) :
    let P := packet p D S
    let C := tensor p D
    (Γ ⊢[PRAAx] identityColumn P A h j t) → (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] inst2 dotBody s (dotData P C g A i j l) ≐
      eqb t s * rem (entry (cell g i t) l) (modulus P)) := by
  intro P C col hl
  let q := modulus P
  let d := width P
  let T := productTable P C
  let X := cell g i s
  let Y := cell A s j
  let Z := cell g i t
  let U := unitVector P
  have unit := raw_packet_tensor_unit_certified (pw p (succ zero)) D C S
    (monic_tensor_unit_search_succeeds _ D _ (big hp) hD (fits D hp))
  have comm := monic_raw_product_vector_comm _ D (polynomial p D) S X Y
    (le_trans Common.one_le_two (big hp)) hD
  refine (dot_body_at P C g A i j s l).eqTrans ((entry_congr comm (.eqRefl l)).eqTrans ?_)
  have ident := (identity_column_at P A h j t s col hs).eqTrans
    (residue_identity_cell_at P h s t hs ht)
  ipra_by_cases e : t ≐ s with *
  · have y := ident.eqTrans (sel_one (eqb_of_eq e.eqSymm))
    have x : ((t ≐ s) :: Γ) ⊢[PRAAx] X ≐ Z := entry_congr (.eqRefl (entry g i)) e.eqSymm
    have eq : ((t ≐ s) :: Γ) ⊢[PRAAx] productVector q T d Y X ≐ productVector q T d U Z := by
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl q,.eqRefl T,.eqRefl d,y,x]
    ipra_rw [eqb_of_eq e,one_mul]
    exact (entry_congr eq (.eqRefl l)).eqTrans
      (certified_left_unit_at P C (unitWord P) Z l (positive D S hp) unit hl)
  · have y := ident.eqTrans (sel_zero ((EulerProduct.eqb_comm' s t).eqTrans (eqb_of_ne e)))
    have z := zero_coordinates_congr d y.eqSymm (packed_zero_coordinates q d)
    ipra_rw [eqb_of_ne e,zero_mul]
    exact zero_coordinates_at _ _ _ (product_vector_zero q T d Y X (.orI₁ z)) hl

private theorem delta_read (t s y : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB (var 1 : PTm 2)) s (pairT t y) ≐ eqb t s * y := by
  rw [inst2_dB]
  exact congrMul (Common.congrEqb (fst_pair t y) (.eqRefl _)) (snd_pair t y)

theorem identity_value_at (p D S g A h m i j t l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) (ht : Γ ⊢[PRAAx] lt t h) :
    let P := packet p D S
    let C := tensor p D
    (Γ ⊢[PRAAx] identityColumn P A h j t) → (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (value P C g A h m i j) l ≐ rem (entry (cell g i t) l) (modulus P)) := by
  intro P C col hl
  let y := rem (entry (cell g i t) l) (modulus P)
  have diagonal : Γ ⊢[PRAAx] ap2 (sumF (dB (var 1))) h (pairT t y) ≐ y :=
    sum_delta (var 1) (x := y) ht
  refine (residue_matrix_product_rect_at P C g A h m i j l hi hj hl).eqTrans ?_
  refine .eqTrans ?_ ((congrAp2 remF diagonal (.eqRefl (modulus P))).eqTrans
    (rem_rem' _ (Common.pos_of_one_le (positive D S hp))))
  refine congrAp2 remF ?_ (.eqRefl _)
  unfold carryDotSum
  dsimp only [P,C,y] at *
  ipra_sum_congr [hs] with [hp,hD,ht,col,hl] using [Fermat.subst_prime]
  ipra_scope s sh Δ shifting [p,D,S,g,A,h,i,j,t,l]
  exact (coordinate_dot p' D' S' g' A' h' i' j' t' s l' hp hD ht hs col hl).eqTrans
    (delta_read _ _ _).eqSymm

#print axioms identity_column_at
#print axioms identity_value_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
