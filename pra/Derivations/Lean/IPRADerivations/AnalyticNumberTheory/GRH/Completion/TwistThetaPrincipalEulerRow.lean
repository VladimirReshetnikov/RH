import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrincipalEulerTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCompactShell

/-! The augmented principal column at a general base modulus. The same
candidate and unmarked selector bit used by the full report supply the
finite mollifier and residual estimates on the interior. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrincipalEulerRow

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (subst_centeredVertex)
open GeneratedExponentTables (count subst_count)
open OrdinaryInvolutionReportChoice (candidateCompact compactWitness subst_compactWitness)
open QuadraticRightBoxGrid (centeredVertex)
open TwistAuditTransfer (passRow subst_passRow)
open TwistChoiceCount (gammaExponent width)
open TwistChoiceSelection (parameters candidateBit candidate_guards)
open TwistThetaEulerObservation (clock)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryBoundaryClosure (subst_selectorData)
open TwistThetaOrdinaryCompactShell (candidate_witness)
open TwistThetaOrdinaryLeftPrefix (target_of_cofinal)
open TwistThetaOrdinaryRationalMollifierCap (stored_mollifier_at_target)
open TwistThetaOrdinaryReportNet (paidCompact subst_gammaExponent)
open TwistThetaOrdinaryReportRow (height_fits_strip)
open TwistThetaOrdinaryReportSchedule (cutoff_fits_time subst_factorHeight subst_factorCap)
open TwistThetaOrdinaryReportVertex (offsetNumerator targetDenominator ordinateNumerator evaluator_at_vertex)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaPrincipalEulerTarget (principal_at_vertex)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaTableMargin (tableErrorDen)
open TwistThetaWidthAnnulus (primeCutoff subst_primeCutoff)
open TwistThetaWidthRefinedScores (widthPrecision subst_widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst clock [tableErrorDen, GaussianRootSchedule.subst_binaryLength, subst_gammaExponent]

set_option maxHeartbeats 1600000 in
theorem passing (q a P k V s p z H J ks S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V)
    (inside : Γ ⊢[PRAAx] le P (primeCutoff q k V))
    (candidate : Γ ⊢[PRAAx] candidateBit P (parameters q a (selectorData q k V s p z)) ≐ one)
    (off : Γ ⊢[PRAAx] inst2 selector P (parameters q a (selectorData q k V s p z)) ≐ zero)
    (hX : Γ ⊢[PRAAx] le (num 768) (q*V)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (scheduled : Γ ⊢[PRAAx] le (width q k H) V)
    (height : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*V))
    (cap : Γ ⊢[PRAAx] le (factorCap H) (q*V))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*V)*(q*V)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k V) p)
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q V (factorHeight H))) (succ ks))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (gain : Γ ⊢[PRAAx] le (num 9*targetDenominator S) (k*offsetNumerator S i))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] passRow q P J ks (centeredVertex J S H i j) (marginAtWidth q V (factorHeight H)) (count q) := by
  have hk₁ : Γ ⊢[PRAAx] le one k := le_trans (by ipra_le!) hk
  have witnesses := candidate_witness q a k V s p z H hq hk₁ hV
  ipra_specialize witnesses at P as compact with [inside, candidate, off]
    using [candidateCompact, subst_compactWitness, subst_primeCutoff, subst_selectorData, subst_inst2,
      Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  ipra_rcases candidate_guards P q a (selectorData q k V s p z) candidate as ⟨prime, _, _, odd, _⟩
  have conductor := le_trans inside (cutoff_fits_time q k V hq hk₁)
  unfold compactWitness at compact
  ipra_obtain paid := compact with [hq, hV, prime, odd, off, hX, hk, hk₁, scheduled, height, cap, threshold,
    clock₀, stage, hS, left, right, gain, hj, hH, conductor] using [AnalyticNumberTheory.Fermat.subst_prime,
      par, subst_inst2, subst_selectorData, subst_factorHeight, subst_factorCap, subst_gammaExponent,
      subst_widthPrecision, RetainedTaylorEvaluationName.subst_clock, subst_clock, targetDenominator,
      offsetNumerator, subst_passRow, subst_count, subst_centeredVertex, subst_marginAtWidth]
  ipra_scope w sh Δ shifting [q, a, P, k, V, s, p, z, H, J, ks, S, i, j]
  let d := pred P'
  let X := q'*V'
  let Y := stripHeight X k' H'
  let A := offsetNumerator S' i'
  let D := targetDenominator S'
  let B := ordinateNumerator S' H' j'
  have read : Δ ⊢[PRAAx] P' ≐ succ d := prime_eq_succ_pred prime
  have prime' : Δ ⊢[PRAAx] Primes.prime (succ d) := by
    ipra_transport prime with [read] using [AnalyticNumberTheory.Fermat.subst_prime]
  have odd' : Δ ⊢[PRAAx] par (succ d) ≐ one := (congrAp1 parF read).eqSymm.eqTrans odd
  have size := le_congr read (.eqRefl _) conductor
  have off' : Δ ⊢[PRAAx] inst2 selector (succ d)
      (parameters q' a' (selectorData q' k' V' s' p' z')) ≐ zero := by
    ipra_transport off with [read] using [subst_inst2]
  have hX₂ : Δ ⊢[PRAAx] le two X := le_trans (by ipra_le!) hX
  have hX₁ := le_trans Common.one_le_two hX₂
  have growth := le_congr (pw_one X) (.eqRefl _) (pw_le_pw_exp hX₁ hk₁)
  have large : Δ ⊢[PRAAx] le (num 48) (pw X k') := le_trans (le_trans (by ipra_le!) hX) growth
  have wide := height_fits_strip X k' H' hX₁
  ipra_rcases evaluator_at_vertex d J' S' H' i' j' prime' odd' hS left right hj hH as ⟨_, hD, hA, hB, _⟩
  unfold paidCompact at paid
  ipra_rcases paid as ⟨clockP, later, comparison⟩
  have mollifier := stored_mollifier_at_target d q' a' k' V' s' p' z' Y A D B hq hV hX₂ large clock₀
    off' hD hA (le_trans hB (mul_le_mul_right D wide))
  have residual := (target_of_cofinal d q' a' k' V' s' p' (fstT (fstT w)) (sndT (fstT w)) z' H'
    (commonHarmonicClock X k') Y A D (fstT (sndT w)) (sndT (sndT w)) B
    prime' odd' hq hV hX₂ hk₁ large scheduled size clock₀ clockP off' hD (le_refl _) (le_refl _) hA gain hB)
    later comparison
  have row := (principal_at_vertex q' d V' k' z' Y J' H' S' i' j' ks' hq prime' odd' hX hk
    height size cap wide threshold hS left right hj hH stage) mollifier residual
  ipra_transport row with [read.eqSymm] using [subst_passRow]

#print axioms passing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrincipalEulerRow
