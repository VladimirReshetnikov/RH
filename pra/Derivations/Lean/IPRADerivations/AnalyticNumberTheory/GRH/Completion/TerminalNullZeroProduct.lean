import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullZero
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct

/-! The live cells of a product matrix are reduced. At precision one,
their base-prime packed zero test detects vanishing of every coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open HeckeColengthMonicResidueRepack (packResidueVector pack_residue_vector_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open TerminalJetResidueProducts (scaledCoordinates zeroCoordinates)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A live product cell has reduced entries, irrespective of the input matrices. -/
theorem product_reduced_at (P C g A n cols i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j cols) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let Y := cell (residueMatrixProductRect P C g A n cols) i j
    Γ ⊢[PRAAx] lt (entry Y l) (modulus P) :=
  lt_congr (residue_matrix_product_rect_at P C g A n cols i j l hi hj hl).eqSymm
    (.eqRefl _) (rem_lt _ _ hq)

/-- Each such cell is its own witness to reduction by the scalar one. -/
theorem product_scaled (P C g A n cols i j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j cols) :
    let Y := cell (residueMatrixProductRect P C g A n cols) i j
    Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) one Y Y := by
  dsimp only
  unfold scaledCoordinates
  ipra_enter [hl] with [hq, hi, hj]
  have red := product_reduced_at (Syn.shift P) (Syn.shift C) (Syn.shift g) (Syn.shift A)
    (Syn.shift n) (Syn.shift cols) (Syn.shift i) (Syn.shift j) (var 0) hq hi hj hl
  exact ((congrAp2 remF (one_mul _) (.eqRefl _)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le hq) red).andE₂).eqSymm

private theorem zero_of_packed_coordinates (p D Y Q d : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hz : Γ ⊢[PRAAx] packResidueVector p D Y ≐ zero)
    (hq : Γ ⊢[PRAAx] Q ≐ p) (hd : Γ ⊢[PRAAx] d ≐ D)
    (red : Γ ⊢[PRAAx] scaledCoordinates Q d one Y Y) :
    Γ ⊢[PRAAx] zeroCoordinates Y d := by
  unfold zeroCoordinates
  ipra_enter [hl] with [hp, hz, hq, hd]
  have read := red.allOpen.wk.impE hl
  simp only [Syn.shift, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at read
  have digitEq := digit_congr (.eqRefl (Syn.shift p)) hz (.eqRefl (var 0))
  have atDigit := pack_residue_vector_at (Syn.shift p) (Syn.shift D) (Syn.shift Y)
    (var 0) hp (lt_congr (.eqRefl _) hd hl)
  exact read.eqTrans ((congrAp2 remF (one_mul _) hq).eqTrans
    (atDigit.eqSymm.eqTrans (digitEq.eqTrans (coef_zero_word hp (var 0)))))

/-- In the precision-one packet a packed zero is the zero vector for
every reduced input. The remaining packet data can be arbitrary. -/
theorem zero_of_pack (p D S Y : PTm k) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hz : Γ ⊢[PRAAx] packResidueVector p D Y ≐ zero) :
    let q := pw p (succ zero)
    let C := monicProductWord q D (prescribedMonicWord p (succ zero) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) one Y Y) →
    (Γ ⊢[PRAAx] zeroCoordinates Y (width P)) := by
  intro q C P red
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  exact zero_of_packed_coordinates p D Y _ _ (le_trans Common.one_le_two hp.andE₁)
    hz (fields.andE₁.eqTrans (pw_one p)) fields.andE₂.andE₁ red

#print axioms product_reduced_at
#print axioms product_scaled
#print axioms zero_of_pack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
