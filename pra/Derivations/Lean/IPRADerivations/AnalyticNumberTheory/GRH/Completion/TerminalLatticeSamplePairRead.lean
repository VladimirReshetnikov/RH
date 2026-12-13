import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairTranslate

/-! Read the comparison through the common library and sample key.
The error budget applies to single translates and is unchanged
by completing the selected basis. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiberVandermonde (table_lookup)
open SpreadColumnBasis (ambient ambient_at)
open SpreadGreedySequence (history subst_history)
open SpreadTranslateTuple (labels subst_labels)
open SpreadTranslateStack (stack width subst_stack subst_width)
open SpreadTranslatedTable (translate subst_translate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalCrossStack (subst_adjust)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (P P' : PTm 3) (θ σ : PTm 1) (q : PTm 2)

theorem paired_translations (W m i k G X x y c a d s K E R : PTm n)
    (field : Γ ⊢[PRAAx] fstT x ≐ a) (e : Γ ⊢[PRAAx] inst1 σ x ≐ y)
    (reader : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i k G X) (small : Γ ⊢[PRAAx] le s d)
    (p : Γ ⊢[PRAAx] translateFits (packetProgram P θ) (packetProgram P' θ) a (k*c) d y E R) :
    let b := history q K x
    let Y := fun C => addressTable W (stack (ambient σ C) b c s x) m i c k (width b s) G X (width b s)
    Γ ⊢[PRAAx] fits true (Y P') (Y P) (k*c) (width b s) E R := by
  intro b Y
  have h := history_fits _ _ σ q K a (k*c) d s x y E R e small field p
  unfold Y b fits fitRow
  ipra_enter [ht,hj] with [e,reader,h] using [subst_fits,subst_inst1,subst_sampleKey,subst_adjust,
    subst_stack,subst_history,subst_width,subst_addressTable,subst_cell]
  ipra_scope [t,j] sh Δ shifting [c,K,x,s]
  have read (C : PTm 3) := translated_at C θ σ _ _ _ _ _ _ _ _ c' (history q K' x') s' t j reader e ht hj
  exact distance_congr (point_congr (read P').eqSymm) (read P).eqSymm (.eqRefl _) (.eqRefl _)
    (fit_at true h ht hj)

theorem paired_programs (F m L N u i k G X x y c a d s K v A B H w r E R : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hn : Γ ⊢[PRAAx] le one N)
    (hg : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] le one R)
    (fit : Γ ⊢[PRAAx] fitsBook H (k*c) w N)
    (h : Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v)
    (field : Γ ⊢[PRAAx] fstT x ≐ a) (e : Γ ⊢[PRAAx] inst1 σ x ≐ y)
    (small : Γ ⊢[PRAAx] le s d)
    (p : Γ ⊢[PRAAx] translateFits (packetProgram P θ) (packetProgram P' θ) a (k*c) d y E R) :
    let b := history q K x
    let W := pool F m (library L m N) u
    let J := fun C => chosenPackets C σ b s x c v A B (book L H k G c w) w
    (Γ ⊢[PRAAx] r ≐ rank A v (width b s)) →
    (Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i k G X) →
    (Γ ⊢[PRAAx] fits true (addressTable W (J P') m i c k v G X r)
      (addressTable W (J P) m i c k v G X r) (k*c) v E R) := by
  intro b W J hr reader
  exact paired_chosen P P' σ F m L N u i k G X x c b s v A B H w r E R hi hn hg hR fit h hr
    (paired_translations P P' θ σ q W m i k G X x y c a d s K E R field e reader small p)

#print axioms paired_translations
#print axioms paired_programs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
