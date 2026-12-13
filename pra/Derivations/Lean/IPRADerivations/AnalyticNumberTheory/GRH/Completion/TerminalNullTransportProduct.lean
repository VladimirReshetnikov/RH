import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingSite

/-! Use a separate direction matrix at each column height. Equality
of the selected determinants on the live columns suffices to identify
the entire product with that on the original raw directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def variableDirectionBody : PTm 2 :=
  let q := fstT (fstT (var 1))
  let z := sndT (fstT (var 1))
  let r := sndT (sndT (var 1))
  let h := sndT (entry (fstT r) (var 0))
  let U := entry (fstT (sndT (var 1))) h
  liftDet (fstT q) (sndT q) (fstT z) (sndT z) (selectedDirections U (entry (sndT r) (var 0)) h) h

theorem variable_direction_body_at (p F S H V A R j : PTm n) :
    let h := sndT (entry A j)
    Γ ⊢[PRAAx] inst2 variableDirectionBody j (directionData p F S H V A R) ≐
      liftDet p F S H (selectedDirections (entry V h) (entry R j) h) h := by
  dsimp only
  ipra_eval [variableDirectionBody,directionData,subst_entry,subst_selectedDirections,subst_liftDet]

def variableDirectionProduct (p F S H V A R d : PTm n) :=
  liftedProduct variableDirectionBody p F S H d (directionData p F S H V A R)
ipra_subst variableDirectionProduct [subst_liftedProduct,subst_directionData]

def directionAgreement (p F S H V U A R d : PTm n) :=
  let h := sndT (entry (Syn.shift A) (var 0))
  let r := entry (Syn.shift R) (var 0)
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    liftDet (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
      (selectedDirections (entry (Syn.shift V) h) r h) h ≐
    liftDet (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
      (selectedDirections (Syn.shift U) r h) h)
ipra_subst directionAgreement [Syn.subst_shift,Syn.shift_subst,subst_liftDet,subst_selectedDirections,subst_entry]

theorem direction_agreement_at (p F S H V U A R d j : PTm n)
    (same : Γ ⊢[PRAAx] directionAgreement p F S H V U A R d) (hj : Γ ⊢[PRAAx] lt j d) :
    let h := sndT (entry A j)
    Γ ⊢[PRAAx] liftDet p F S H (selectedDirections (entry V h) (entry R j) h) h ≐
      liftDet p F S H (selectedDirections U (entry R j) h) h := by
  dsimp only
  ipra_elim same at j with [hj] using [directionAgreement,subst_liftDet,subst_selectedDirections,subst_entry]

theorem variable_direction_product (p F S H V U A R d : PTm n)
    (same : Γ ⊢[PRAAx] directionAgreement p F S H V U A R d) :
    Γ ⊢[PRAAx] variableDirectionProduct p F S H V A R d ≐ directionProduct p F S H U A R d := by
  apply product_fold_congr_bounded variableDirectionBody directionBody
  ipra_enter [hj] with [same] using [subst_directionData,subst_directionAgreement]
  ipra_scope j sh Δ shifting [p,F,S,H,V,U,A,R,d]
  exact (variable_direction_body_at p' F' S' H' V' A' R' j).eqTrans
    ((direction_agreement_at p' F' S' H' V' U' A' R' d' j same hj).eqTrans
      (direction_body_at p' F' S' H' U' A' R' j).eqSymm)

#print axioms variable_direction_body_at
#print axioms direction_agreement_at
#print axioms variable_direction_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
