import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueDescent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLibrary

/-! Preload a block of constant polynomials for the packet amplitude. The later library extension for the source coefficients preserves all these addresses, independently of its height. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_left append_length entry_congr)
open TerminalLatticeSample (library libraryBody literal pool get pool_at literal_value subst_samples)
open TerminalGeneratorProjection (target subst_target)
open SourceCoefficientReductionSignedScalar (signed_zero signed_one)
open SourceCoefficientReductionUniqueDescent (signed_natural)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem address_lt (L m N p q : PTm n) (hp : Γ ⊢[PRAAx] le p N) (hq : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] lt (literal L p q) (length (library L m N)) := by
  let Y := sequence libraryBody (succ (pairT N N)) m
  have h : Γ ⊢[PRAAx] lt (pairT p q) (length Y) :=
    lt_congr (.eqRefl _) (sequence_length _ _ _).eqSymm (Order.lt_succ_of_le (pairT_mono hp hq))
  exact lt_congr (.eqRefl _) (append_length L Y).eqSymm (by unfold literal; ipra_le sl h)

theorem preserve (F m L B u j : PTm n) (h : Γ ⊢[PRAAx] lt j (length L)) :
    Γ ⊢[PRAAx] get (pool F m (append L B) u) j ≐ get (pool F m L u) j := by
  have h' := lt_of_lt_of_le h (le_congr (.eqRefl _) (append_length L B).eqSymm (le_add_right _ _))
  have rem_short := Foundations.FiniteSetExponential.rem_of_lt
    (Common.pos_of_one_le (Common.one_le_succ _)) (lt_of_lt_of_le h (le_succ_self _))
  have rem_long := Foundations.FiniteSetExponential.rem_of_lt
    (Common.pos_of_one_le (Common.one_le_succ _)) (lt_of_lt_of_le h' (le_succ_self _))
  refine (pool_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (pool_at _ _ _ _ _).eqSymm)
  ipra_rw [rem_long,rem_short,append_left (b := B) h] using [subst_samples]

theorem available (F m L N A u i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (ha : Γ ⊢[PRAAx] le one A) :
    let W := pool F m (library (library L m A) m N) u
    Γ ⊢[PRAAx] labels W m i (literal L zero zero) (literal L one zero) (literal L A zero) A := by
  intro W
  let B := sequence libraryBody (succ (pairT N N)) m
  have get_at (p : PTm n) (hp : Γ ⊢[PRAAx] le p A) :
      Γ ⊢[PRAAx] target (get W (literal L p zero)) m i ≐ SourceCoefficientReductionSignedScalar.signed p zero := by
    change Γ ⊢[PRAAx] target (get (pool F m (append (library L m A) B) u) (literal L p zero)) m i ≐ _
    ipra_rw [preserve F m (library L m A) B u _ (address_lt L m A p zero hp (zero_le _))]
      using [subst_target]
    exact literal_value F m L A u i p zero hi hp (zero_le _)
  exact .andI ((get_at _ (zero_le _)).eqTrans signed_zero)
    (.andI ((get_at _ ha).eqTrans signed_one) ((get_at _ (le_refl _)).eqTrans (signed_natural _)))

#print axioms address_lt
#print axioms preserve
#print axioms available

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
