import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairBound

/-! Every address in the appended interval is self-paired.
The integer decoding uses both projections of the address
and does not require it to be a canonical pair code. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append_length append_right)
open RationalIntegerNormalization (integerCode subst_integerCode)
open SourceCoefficientReductionSignedScalar (signed)
open TerminalGeneratorProjection (subst_target)
open TerminalLatticeCyclic (scale_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalDistanceOrder (distance_congr)
open MetricTactics (distance_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem library_interval (L m N j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ (pairT N N))) :
    let C := library L m N
    Γ ⊢[PRAAx] entry C (rem (length L+j) (succ (length C))) ≐
      constantRow (integerCode (⟨fstT j,sndT j⟩ : ZT n)) m := by
  intro C
  let A := sequence libraryBody (succ (pairT N N)) m
  have b : Γ ⊢[PRAAx] lt j (length A) := lt_congr (.eqRefl _) (sequence_length _ _ _).eqSymm hj
  have u : Γ ⊢[PRAAx] lt (length L+j) (length C) :=
    lt_congr (.eqRefl _) (append_length L A).eqSymm (by ipra_le sl b)
  have w := lt_of_lt_of_le u (le_succ_self _)
  have z := Foundations.FiniteSetExponential.rem_of_lt (Common.pos_of_one_le (Common.one_le_succ _)) w
  refine (Foundations.SequenceComposition.entry_congr (.eqRefl _) z).eqTrans
    ((append_right b).eqTrans ((sequence_decode libraryBody (x := m) hj).eqTrans ?_))
  ipra_eval [libraryBody,subst_constantRow,subst_integerCode,ZT.subst]

theorem interval_distance (F m L N u i j E R : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (succ (pairT N N)))
    (hR : Γ ⊢[PRAAx] le one R) :
    let W := pool F m (library L m N) u
    let z := evaluation W m i (length L+j)
    Γ ⊢[PRAAx] distanceBounded (point z) z E R := by
  intro W z
  have val : Γ ⊢[PRAAx] z ≐ signed (fstT j) (sndT j) := by
    unfold z W evaluation
    ipra_rw [pool_at F m (library L m N) u (length L+j),library_interval L m N j hj]
      using [subst_target,subst_samples]
    exact (unscaled _ _ _ _ i (scale_positive _ _ _) hi).eqTrans
      (constant_value _ _ _ (le_trans (Common.one_le_succ _) hi))
  exact distance_congr ((point_congr val).eqTrans (point_embed _)).eqSymm val.eqSymm
    (.eqRefl _) (.eqRefl _) (distance_refl hR)

#print axioms library_interval
#print axioms interval_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
