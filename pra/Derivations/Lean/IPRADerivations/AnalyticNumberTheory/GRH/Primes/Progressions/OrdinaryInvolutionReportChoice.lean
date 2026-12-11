import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionModulusOneNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportNet
import IPRADerivations.Core.InductTactics

/-! Cofinal compact comparisons at the actual unmarked candidates
supply the fixed report net on every shell of the ordinary selector. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionReportChoice

open_ipra
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open TwistAuditCertificate (passNet subst_passNet pass_net_margin_mono)
open TwistChoiceSelection (parameters candidateBit candidate_guards chosen)
open TwistThetaEulerSchedule (shellCount finalWidth finalCutoff)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth margin_positive)
open TwistThetaFixedNetChoice (localNetUpTo netData)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryBoundaryClosure (subst_selectorData)
open TwistThetaOrdinaryReportGrid (points subst_points)
open TwistThetaOrdinaryReportNet (paidCompact subst_paidCompact passing_report_net subst_gammaExponent)
open TwistThetaOrdinaryReportSchedule (startingWidth tableStage subst_startingWidth subst_tableStage
  subst_factorHeight subst_factorCap shell_row_bounds shell_common_schedules cutoff_fits_time)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaWidthAnnulus (primeCutoff widthAt subst_primeCutoff subst_widthAt)
open TwistThetaWidthRefinedScores (widthPrecision subst_widthPrecision)
open OrdinaryInvolutionFixedNet (eulerCutoff)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionModulusOneNet (localNets test modulus_one_margin_le choose_modulus_one_net)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two clocks and two cutoff extensions are existentially chosen
once for the whole compact portion of this candidate's chart. -/
def compactWitness (d q k V z H : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let x : PTm (n+1) := var 0
  .ex (paidCompact (sh d) (sh q) (sh k) (sh V) (sh z) (sh H)
    (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x)))

ipra_subst compactWitness [subst_paidCompact, Syn.subst_shift, Syn.shift_subst]

/-- Only primes passing the original membership test and missed by the
literal score detector require a compact reciprocal comparison. -/
def candidateCompact (q a k V s p₀ z H : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let P : PTm (n+1) := var 0
  let y := parameters (sh q) (sh a) (selectorData (sh q) (sh k) (sh V) (sh s) (sh p₀) (sh z))
  .all (le P (primeCutoff (sh q) (sh k) (sh V)) ⟶
    (candidateBit P y ≐ one) ⟶ (inst2 selector P y ≐ zero) ⟶
    compactWitness (pred P) (sh q) (sh k) (sh V) (sh z) (sh H))

ipra_subst candidateCompact [subst_compactWitness, subst_selectorData, subst_primeCutoff,
  subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- The remaining comparison is at the original upper width and original
candidate cutoff of each shell. -/
def shellCompact (q a k W N s p₀ z H : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  .all (lt i (sh N) ⟶ candidateCompact (sh q) (sh a) (sh k) (widthAt (sh W) (succ i))
    (sh s) (sh p₀) (sh z) (sh H))

ipra_subst shellCompact [subst_candidateCompact, subst_widthAt, Syn.subst_shift, Syn.shift_subst]

private theorem net_at_candidate
    (P k V s p₀ z H clock Y₀ J ks Q L B : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (hV : Γ ⊢[PRAAx] le one V) (wide : Γ ⊢[PRAAx] le (num 768) (modulus*V))
    (hk : Γ ⊢[PRAAx] le (num 16) k) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width modulus k H) V)
    (height : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (modulus*V))
    (conductor : Γ ⊢[PRAAx] le P (pw (modulus*V) (two*k)))
    (cap : Γ ⊢[PRAAx] le (TwistThetaRightGammaUniformWindow.factorCap H) (modulus*V))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*TwistChoiceCount.gammaExponent (factorHeight H)))
      ((modulus*V)*(modulus*V)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision modulus k V) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector P (parameters modulus residue (selectorData modulus k V s p₀ z)) ≐ zero)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (modulus*V) k) clock)
    (hY : Γ ⊢[PRAAx] le (stripHeight (modulus*V) k H) Y₀)
    (stage : Γ ⊢[PRAAx] le (tableStage (modulus*V) H) (succ ks))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hB : Γ ⊢[PRAAx] le one B)
    (compact : Γ ⊢[PRAAx] compactWitness (pred P) modulus k V z H) :
    let net := points J (denominatorT Q L H B) H (firstT Q L H B)
    Γ ⊢[PRAAx] passNet one P J ks net (marginAtWidth modulus V (factorHeight H)) := by
  intro net
  unfold compactWitness at compact
  ipra_obtain paid := compact with [prime, odd, hV, wide, hk, scheduled, height, conductor, cap, threshold,
    clock₀, off, hp, hY, stage, hH, gain, hQ, hL, hB]
    using [net, modulus, residue, subst_factorCap, subst_factorHeight, subst_gammaExponent,
      subst_passNet, subst_points, subst_denominatorT, subst_firstT, subst_marginAtWidth, subst_widthPrecision,
      subst_selectorData, subst_inst2, subst_tableStage, AnalyticNumberTheory.Fermat.subst_prime]
  ipra_scope w sh Δ shifting [P, k, V, s, p₀, z, H, clock, Y₀, J, ks, Q, L, B]
  let d := pred P'
  have read : Δ ⊢[PRAAx] P' ≐ succ d := prime_eq_succ_pred prime
  have hp' : Δ ⊢[PRAAx] Primes.prime (succ d) := by
    ipra_transport prime with [read] using [AnalyticNumberTheory.Fermat.subst_prime]
  have odd' : Δ ⊢[PRAAx] par (succ d) ≐ one := (congrAp1 parF read).eqSymm.eqTrans odd
  have conductor' : Δ ⊢[PRAAx] le (succ d) (pw (modulus*V') (two*k')) :=
    le_congr read (.eqRefl _) conductor
  have off' : Δ ⊢[PRAAx] inst2 selector (succ d)
      (parameters modulus residue (selectorData modulus k' V' s' p₀' z')) ≐ zero := by
    let y := parameters modulus residue (selectorData modulus k' V' s' p₀' z')
    have e : Δ ⊢[PRAAx] inst2 selector P' y ≐ inst2 selector (succ d) y := by
      ipra_congr (inst2 selector (var 0) (var 1) : PTm 2) with [read, .eqRefl y] using [subst_inst2]
    exact e.eqSymm.eqTrans off
  have hq : Δ ⊢[PRAAx] le one (modulus : PTm (n+1)) := by ipra_le! using [modulus]
  have original := passing_report_net d modulus residue k' V' s' p₀' z' H' clock' Y₀' J' ks' Q' L' B'
    (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT (sndT w)) hp' odd' hq hV wide hk scheduled height
    conductor' cap threshold clock₀ off' hp hY stage hH gain hQ hL hB paid
  let B₁ := marginAtWidth one (modulus*V') (factorHeight H')
  let B₂ := marginAtWidth modulus V' (factorHeight H')
  let net' := points J' (denominatorT Q' L' H' B') H' (firstT Q' L' H' B')
  have relaxed := pass_net_margin_mono (Γ := Δ) one (succ d) J' ks' net' B₁ B₂
    (margin_positive one (modulus*V') (factorHeight H')) (modulus_one_margin_le V' (factorHeight H')) original
  change Δ ⊢[PRAAx] passNet one P' J' ks' net' B₂
  ipra_transport relaxed with [read.eqSymm] using [subst_passNet]

private theorem local_at_shell (k W N i s z H J ks Q L B : PTm n)
    (hk : Γ ⊢[PRAAx] le (num 16) k) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (early : Γ ⊢[PRAAx] lt i N) (ready : Γ ⊢[PRAAx] le (startingWidth modulus k H) W)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let V := widthAt W (succ i)
    let U := widthAt W N
    let p₀ := widthPrecision modulus k U
    let D := primeCutoff modulus k V
    let y := parameters modulus residue (selectorData modulus k V s p₀ z)
    let net := points J (denominatorT Q L H B) H (firstT Q L H B)
    (Γ ⊢[PRAAx] le (tableStage (modulus*U) H) ks) →
    (Γ ⊢[PRAAx] candidateCompact modulus residue k V s p₀ z H) →
    (Γ ⊢[PRAAx] localNetUpTo one D y J ks net (marginAtWidth modulus V (factorHeight H))) := by
  intro V U p₀ D y net largeStage reports
  unfold localNetUpTo
  ipra_enter [inRange, candidate, off] with [hk, gain, early, ready, hQ, hL, hB, hH, largeStage, reports]
    using [V, U, p₀, D, y, net, modulus, residue, subst_widthAt, subst_primeCutoff, subst_widthPrecision,
      subst_startingWidth, subst_tableStage, subst_factorHeight, subst_points, subst_denominatorT, subst_firstT,
      subst_marginAtWidth, subst_passNet, subst_candidateCompact]
  ipra_scope P sh Δ shifting [k, W, N, i, s, z, H, J, ks, Q, L, B]
  let V' := widthAt W' (succ i')
  let U' := widthAt W' N'
  let p' := widthPrecision modulus k' U'
  let y' := selectorData modulus k' V' s' p' z'
  have hq : Δ ⊢[PRAAx] le one (modulus : PTm (n+1)) := by ipra_le! using [modulus]
  have hk₁ : Δ ⊢[PRAAx] le one k' := le_trans (by ipra_le!) hk
  ipra_rcases candidate_guards P modulus residue y' candidate as ⟨prime, _, _, odd, _⟩
  ipra_rcases shell_row_bounds modulus k' H' W' i' hq ready as ⟨hV, scheduled, wide, height, cap, threshold⟩
  ipra_rcases shell_common_schedules modulus k' W' N' H' i' hk₁ early as ⟨clock₀, heightMax, harmonic, stage⟩
  have stagePaid := le_trans stage (Common.succ_le_succ largeStage)
  have conductor := le_trans inRange (cutoff_fits_time modulus k' V' hq hk₁)
  ipra_specialize reports at P as compact with [inRange, candidate, off]
    using [candidateCompact, subst_compactWitness, subst_primeCutoff, subst_selectorData, subst_inst2, modulus, residue,
      Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  exact net_at_candidate P k' V' s' p' z' H' (commonHarmonicClock (modulus*U') k')
    (stripHeight (modulus*U') k' H') J' ks' Q' L' B' prime odd hV wide hk scheduled height conductor cap threshold
    clock₀ off harmonic heightMax stagePaid hH gain hQ hL hB compact

/-- A single report rectangle and stage work for all the detector shells. -/
theorem local_nets_of_compact (k W N s z H J ks Q L B : PTm n)
    (hk : Γ ⊢[PRAAx] le (num 16) k) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (ready : Γ ⊢[PRAAx] le (startingWidth modulus k H) W)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let U := widthAt W N
    let p₀ := widthPrecision modulus k U
    let net := points J (denominatorT Q L H B) H (firstT Q L H B)
    (Γ ⊢[PRAAx] le (tableStage (modulus*U) H) ks) →
    (Γ ⊢[PRAAx] shellCompact modulus residue k W N s p₀ z H) →
    (Γ ⊢[PRAAx] localNets k W N (factorHeight H) J ks net s p₀ z) := by
  intro U p₀ net stage reports
  unfold localNets
  ipra_enter [early] with [hk, gain, ready, hQ, hL, hB, hH, stage, reports]
    using [U, p₀, net, modulus, residue, subst_widthAt, subst_widthPrecision, subst_startingWidth,
      subst_factorHeight, subst_tableStage, subst_points, subst_denominatorT, subst_firstT, subst_marginAtWidth, subst_shellCompact]
  ipra_scope i sh _ shifting [k, W, N, s, z, H, J, ks, Q, L, B]
  ipra_specialize reports at i as shell with [early]
    using [shellCompact, subst_candidateCompact, subst_widthAt, Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  exact (local_at_shell k' W' N' i s' z' H' J' ks' Q' L' B' hk gain early ready hQ hL hB hH)
    stage shell

/-- The native Euler supply selects a prime in the prescribed progression
whose original modulus-one table passes at every actual report vertex. -/
theorem choose_report_of_compact (k W s z H J ks Q L B pᵣ : PTm n)
    (hk : Γ ⊢[PRAAx] le (num 16) k) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (ready : Γ ⊢[PRAAx] le (startingWidth modulus k H) W)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let Z := eulerCutoff k W
    let U := finalWidth W Z
    let p₀ := widthPrecision modulus k U
    let net := points J (denominatorT Q L H B) H (firstT Q L H B)
    let C := marginAtWidth modulus U (factorHeight H)
    let D := finalCutoff modulus k W Z
    let X := parameters modulus residue (netData J ks net C)
    let P := chosen test D X
    (Γ ⊢[PRAAx] le (tableStage (modulus*U) H) ks) →
    (Γ ⊢[PRAAx] shellCompact modulus residue k W (shellCount Z) s p₀ z H) →
    (Γ ⊢[PRAAx] le P D ⋏ (candidateBit P X ≐ one) ⋏ passNet one P J ks net C) := by
  intro Z U p₀ net C D X P stage comparisons
  have hW : Γ ⊢[PRAAx] le one W := by ipra_le! with [ready] using [startingWidth]
  have hk₂ : Γ ⊢[PRAAx] le two k := le_trans (by ipra_le!) hk
  have rows := (local_nets_of_compact k W (shellCount Z) s z H J ks Q L B
    hk gain ready hQ hL hB hH) stage comparisons
  exact choose_modulus_one_net k W (factorHeight H) J ks net s p₀ z pᵣ hW hk₂ rows

#print axioms local_nets_of_compact
#print axioms choose_report_of_compact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionReportChoice
