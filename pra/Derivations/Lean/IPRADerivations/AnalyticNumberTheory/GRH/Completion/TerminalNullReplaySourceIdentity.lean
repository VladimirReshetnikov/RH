import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceFilling

/-! A single assignment at the lifted precision works for every
column. Compare products before projecting to any output coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem record_at (Q N T V d j : PTm n)
    (shape : Γ ⊢[PRAAx] slotLayout Q N T V d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] slotRecord Q N (entry T j) (entry V j) := by
  ipra_elim shape at j with [hj] using [slotLayout,subst_slotRecord,subst_entry]

theorem filling_replay (p F S H m J U M K A B E N r Q x T V d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (shape : Γ ⊢[PRAAx] slotLayout Q N T V d) :
    let W := tables p F S H m J U M K A B E N r Q
    let w := assignment p F S H W x Q N m
    Γ ⊢[PRAAx] filling p F S H w (slotFilling N T V d) d ≐
      rawProduct p F S H U x N m T V d := by
  dsimp only
  apply product_fold_congr_bounded fillingBody rawBody
  ipra_enter [hj] with [hp,hF,shape] using [Fermat.subst_prime,subst_slotLayout,subst_fillingData,
    subst_assignment,subst_tables,subst_slotFilling,subst_rawData]
  ipra_scope j sh Δ shifting [p,F,S,H,m,J,U,M,K,A,B,E,N,r,Q,x,T,V,d]
  have slot := record_at Q' N' T' V' d' j shape hj
  let W := tables p' F' S' H' m' J' U' M' K' A' B' E' N' r' Q'
  exact (filling_body_at _ _ _ _ _ _ _).eqTrans
    ((column_slot p' F' S' H' W x' Q' N' m' T' V' d' j hj).eqTrans
      ((direction_det p' F' S' H' m' J' U' M' K' A' B' E' N' r' Q' _ _ x' hp hF slot).eqTrans
        (raw_body_at _ _ _ _ _ _ _ _ _ _ _).eqSymm))

#print axioms record_at
#print axioms filling_replay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
