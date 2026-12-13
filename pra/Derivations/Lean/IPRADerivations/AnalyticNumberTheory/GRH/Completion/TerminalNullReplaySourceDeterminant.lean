import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceFactors

/-! Column-wise natural factors pull out of the lifted determinant
including at width greater than one. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open GaussianPolynomialDeterminant (wordCode)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueDeterminant (factorBody factorData productTerm residue_determinant_scale_terms_at)
open HeckeColengthPackedProducts (productTable subst_productTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_term_at (w : PTm 2) (p F S H z A B h u l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (cols : Γ ⊢[PRAAx] scaledColumns w (pw p (succ H)) F z A B h)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let P := liftPacket p F S H
    let T := productTable P (liftTensor p F H)
    Γ ⊢[PRAAx] entry (productTerm (modulus P) T (width P) (unit P) B h u) l ≐
      rem (ap2 (prodF w) h z * entry (productTerm (modulus P) T (width P) (unit P) A h u) l)
        (modulus P) := by
  have hs := scale_fold factorBody factorBody w p F S H _ _ _ h hp hF
    (factors w p F H z A B h (wordCode h u) cols)
  exact (scale_entry _ _ _ _ _ _ hs hl).eqTrans
    (congrAp2 remF (.eqRefl _) (lift_fields p F S H).andE₁.eqSymm)

theorem scale_det_at (w : PTm 2) (p F S H z A B h l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (cols : Γ ⊢[PRAAx] scaledColumns w (pw p (succ H)) F z A B h)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (liftDet p F S H B h) l ≐
      rem (ap2 (prodF w) h z * entry (liftDet p F S H A h) l) (pw p (succ H)) := by
  have e := lift_fields (Γ := Γ) p F S H
  have live := lt_congr (.eqRefl l) e.andE₂.eqSymm hl
  refine (residue_determinant_scale_terms_at _ _ _ _ B A h l _ (lift_positive p F S H hp) live ?_).eqTrans
    (congrAp2 remF (.eqRefl _) e.andE₁)
  ipra_enter [hu] with [hp,hF,cols,hl] using [subst_scaledColumns,Fermat.subst_prime,
    subst_liftPacket,modulus,width,subst_unit,subst_productTable,subst_liftTensor]
  exact scale_term_at w _ _ _ _ _ _ _ _ _ _ hp hF cols hl

theorem scale_det (w : PTm 2) (p F S H z A B h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (cols : Γ ⊢[PRAAx] scaledColumns w (pw p (succ H)) F z A B h) :
    Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F (ap2 (prodF w) h z)
      (liftDet p F S H A h) (liftDet p F S H B h) := by
  unfold scaledCoordinates
  ipra_enter [hl] with [hp,hF,cols] using [subst_scaledColumns,Fermat.subst_prime,subst_entry,subst_liftDet]
  exact scale_det_at w _ _ _ _ _ _ _ _ _ hp hF cols hl

#print axioms scale_term_at
#print axioms scale_det_at
#print axioms scale_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
