import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDirections

/-! The field matrix update and its serial row additions have identical packed cells. This identifies which coefficients can be reused at higher precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fieldShear (p F S Z r h : PTm n) :=
  pivotMatrix (packet p F S) (tensor p F) Z one r h
ipra_subst fieldShear

def addRows (p F S H g B h r : PTm n) :=
  fixedCarryShearPrefix (liftPacket p F S H) (liftTensor p F H) g B h r h
ipra_subst addRows

private theorem pack_reduced (p F X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift X) (var 0) ≐ rem (entry (Syn.shift Y) (var 0)) (Syn.shift p))) :
    Γ ⊢[PRAAx] packResidueVector p F X ≐ packResidueVector p F Y := by
  refine word_ext hp (pack_residue_vector_lt _ _ _ hp) (pack_residue_vector_lt _ _ _ hp) ?_
  let Δ := lt (var 0) (Syn.shift F) :: Γ.map Fm.shift
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift F) := Prf.hyp0
  have pos : Δ ⊢[PRAAx] le one (Syn.shift p) := (Order.shift_one_le hp).wk
  simp only [Syn.shift,subst_packResidueVector]
  refine (pack_residue_vector_at _ _ _ _ pos hl).eqTrans ?_
  exact (congrAp2 remF (h.allOpen.wk.impE hl) (.eqRefl _)).eqTrans
    ((rem_rem' _ (Common.pos_of_one_le pos)).eqTrans (pack_residue_vector_at _ _ _ _ pos hl).eqSymm)

theorem field_shear_at (p F S Z r g h i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hr : Γ ⊢[PRAAx] lt r h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    let P := packet p F S
    let C := tensor p F
    let B := fieldShear p F S Z r h
    Γ ⊢[PRAAx] fieldCell p F (shear P C Z r g h) i j ≐
      fieldCell p F (addRows p F S zero g B h r) i j := by
  intro P C B
  have pos := le_trans Common.one_le_two hp.andE₁
  unfold fieldCell
  refine pack_reduced _ _ _ _ pos ?_
  dsimp only [P,C,B]
  ipra_enter [hl] with [hp,hF,hr,hi,hj] using [Fermat.subst_prime,subst_packResidueVector,
    subst_cell,subst_shear,subst_packet,subst_tensor,subst_addRows,subst_fieldShear]
  ipra_scope l sh Δ shifting [p,F,S,Z,r,g,h,i,j]
  have f := packet_fields (Γ := Δ) p' F' S'
  have e := shear_at _ F' (polynomial p' F') S' Z' r' g' h' i' j' l
    (big hp) hF (fits _ hp) hr hi hj (lt_congr (.eqRefl _) f.andE₂.eqSymm hl)
  exact e.eqTrans (congrAp2 remF (.eqRefl _) f.andE₁)

#print axioms field_shear_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
