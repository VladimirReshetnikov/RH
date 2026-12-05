import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealReciprocalPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrunedSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerRealFactorReadback

/-! Exact axis weights and the paid comparison from a generated signed
reciprocal prefix to the original weighted character sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealRawPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ComplexLogarithmRemainder (code oneCode scale normSq normSq_eval eval_re_code eval_im_code)
open GaussianRootAlgebra (sub re_sub im_sub re_scale im_scale re_one im_one)
open GaussianRationalHorner (ofGaussian qmul positive_product ofGaussian_canonical ofGaussian_represents)
open GaussianRationalMetric (bounded distanceBounded bounded_of_same_denominator qsub_represents)
open GaussianRationalSyntheticDivision (qmul_congr rescale_to)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GeneratedRealReciprocalPrefix (data reciprocalRow reciprocalBody reciprocal_body_at prefix_eq)
open GeneratedRealCharacterMargin (exactValue)
open GeneratedRealCharacterSample (signedPoint sample_near_signed)
open GeneratedRealSignBits (positive negative signs_zero signs_one signs_negative)
open GeneratedRealCharacterTable (digit)
open GeneratedRealCharacterDigits (squarePrincipal)
open CharacterHalfTurnReadback (halfTurnClock)
open RawExponentTableProgram (totientT)
open GeneratedExponentTables (count block subst_block)
open ComplexQuarticVariation (weight weightedPhase weight_bound)
open NonprincipalExponentCoefficient (valueTable subst_valueTable)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- At any phase clock, the original weighted phase at real exponent one is
the rounded real weight. -/
theorem weighted_at_one (K p i : PTm n) :
    Γ ⊢[PRAAx] weightedPhase K p one one zero zero one (succ i) ≐ weight K one one (succ i) :=
  (qmul_congr (.eqRefl _) (NonrealEulerRealFactorReadback.zero_ordinate p (succ i) one (le_refl one))).eqTrans
    (GaussianReciprocalHorner.qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K)))

/-- The original root weight differs from the genuine reciprocal by at most
one unit of its dyadic denominator. -/
theorem weight_near_reciprocal (K i : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (weight K one one (succ i)) (ofGaussian oneCode (succ i)) one (unit K) := by
  let N := succ i
  let D := unit K
  let U := rootWeight K one one N
  let W := scale U oneCode
  let R := rem D N
  let E := D*N
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ i
  have hD : Γ ⊢[PRAAx] le one D := unit_positive K
  have hE := positive_product D N hD hN
  have h := div_mod_at (Γ := Γ) (x := D) (Prf.eqRefl N)
  have hh := natEq h.andE₁
  have ue : Γ ⊢[PRAAx] U ≐ quo D N := root_weight_at_one K i
  have hu := natEq ue
  have left := rescale_to (weight K one one N) W D N E
    (ofGaussian_represents W D hD) (.eqRefl _)
  have right := rescale_to (ofGaussian oneCode N) oneCode N D E
    (ofGaussian_represents _ _ hN) (mul_comm _ _)
  have rep := qsub_represents _ _ _ _ E hE left right
  have en : Γ ⊢[PRAAx] normSq (sub (scale N W) (scale D oneCode)) ≐ R*R := by
    apply deriveNat
    simp only [W,normSq_eval,re_sub,im_sub,re_scale,im_scale,re_one,im_one,Q.mk_mul,map_mul,hu]
    simp only [Q.mk_add,Q.mk_mul,map_add,map_mul] at hh
    rw [hh]
    ring
  have hRN := le_trans (le_succ_self R) h.andE₂
  have hsq := le_congr en.eqSymm (.eqRefl _)
    (le_trans (mul_le_mul_right R hRN) (mul_le_mul_left N hRN))
  have hb := bounded_of_same_denominator hE rep hsq
  exact distance_radius_mono _ _ N E one D hE hD
    (le_congr (mul_comm D N) (one_mul E).eqSymm (le_refl _)) hb

private theorem signed_bound_of_bits (q o r P M : PTm n)
    (hp : Γ ⊢[PRAAx] positive (digit q o r) ≐ P) (hm : Γ ⊢[PRAAx] negative (digit q o r) ≐ M)
    (h : (𝔞 P-𝔞 M)^2 = (0 : Groth (Q Γ)) ∨ (𝔞 P-𝔞 M)^2 = 1) :
    Γ ⊢[PRAAx] bounded (signedPoint q o r) one one := by
  let a := code (ZT.ofNat (positive (digit q o r))) (ZT.ofNat zero)
  let b := code (ZT.ofNat (negative (digit q o r))) (ZT.ofNat zero)
  have rep := qsub_represents (Γ := Γ) _ _ a b one (le_refl one)
    (ofGaussian_represents a one (le_refl one)) (ofGaussian_represents b one (le_refl one))
  change Γ ⊢[PRAAx] bounded (signedPoint q o r) one one
  apply bounded_of_same_denominator (le_refl one) rep
  have norm : 𝔞(normSq (sub a b)) = (𝔞 P-𝔞 M)^2 := by
    simp only [a,b,normSq_eval,re_sub,im_sub,eval_re_code,eval_im_code,ZT.toZ_ofNat,
      natEq hp,natEq hm,Q.mk_zero,map_zero]
    ring
  have h' : Γ ⊢[PRAAx] le (normSq (sub a b)) one := by
    rcases h with h₀ | h₁
    · have ez : Γ ⊢[PRAAx] normSq (sub a b) ≐ zero := by
        apply deriveNat
        rw [norm,h₀,Q.mk_zero,map_zero]
      exact le_congr ez.eqSymm (.eqRefl _) (zero_le one)
    · have e₁ : Γ ⊢[PRAAx] normSq (sub a b) ≐ one := by
        apply deriveNat
        rw [norm,h₁,Q.mk_one,map_one]
      exact le_congr e₁.eqSymm (.eqRefl _) (le_refl one)
  exact le_congr (.eqRefl _) (one_mul one).eqSymm h'

private theorem signed_bound (q o r : PTm n) :
    Γ ⊢[PRAAx] bounded (signedPoint q o r) one one := by
  let d := digit q o r
  refine .orE (eq_or_ne d zero) ?_ ?_
  · have tags := signs_zero (Γ := (d ≐ zero)::Γ) Prf.hyp0
    exact signed_bound_of_bits q o r zero zero tags.andE₁ tags.andE₂ (.inl (by
      ipra_simps
      ring))
  · let Δ := neg (d ≐ zero)::Γ
    have nz : Δ ⊢[PRAAx] neg (d ≐ zero) := Prf.hyp0
    refine .orE (eq_or_ne (Γ := Δ) d one) ?_ ?_
    · have tags := signs_one (Γ := (d ≐ one)::Δ) Prf.hyp0
      exact signed_bound_of_bits q o r one zero tags.andE₁ tags.andE₂ (.inr (by
        ipra_simps
        ring))
    · have tags := signs_negative (Γ := neg (d ≐ one)::Δ) nz.wk Prf.hyp0
      exact signed_bound_of_bits q o r zero one tags.andE₁ tags.andE₂ (.inr (by
        ipra_simps
        ring))

private theorem row_distance (q o c K p s i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] squarePrincipal q o)
    (hc : Γ ⊢[PRAAx] le (halfTurnClock (totientT q) s) c) (hK : Γ ⊢[PRAAx] le s K) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ChangedLevelCharacterSamples.sample q o c (succ i)) (weightedPhase K p one one zero zero one (succ i)))
      (reciprocalRow q o i) two (unit s) := by
  let W := weight K one one (succ i)
  let Z := signedPoint q o (rem (succ i) q)
  let hD := unit_positive (Γ := Γ) s
  have hw : Γ ⊢[PRAAx] bounded W one one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K one one (succ i)))
      (weight_bound K one one (succ i))
  have du : Γ ⊢[PRAAx] le (unit s) (unit K) := GaussianExponentialReference.unit_monotone hK
  have wd := distance_radius_mono_den hD du (weight_near_reciprocal K i)
  have h := GaussianNameArithmetic.product_distance _ Z W _ one one (unit s) one one
    hD (sample_near_signed q o c (succ i) s hq ho hh hc) wd hw (signed_bound _ _ _)
  exact distance_congr (qmul_congr (.eqRefl _) (weighted_at_one K p i).eqSymm)
    (.eqRefl _) (by ipra_ring) (.eqRefl _) h

/-- At any fixed cutoff, the original real-axis evaluator agrees with the exact
signed reciprocal value to twice the cutoff times the chosen per-row precision. -/
theorem prefix_distance (q o c K p s Y : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] squarePrincipal q o)
    (hc : Γ ⊢[PRAAx] le (halfTurnClock (totientT q) s) c) (hK : Γ ⊢[PRAAx] le s K) :
    Γ ⊢[PRAAx] distanceBounded (shortPrefix Y q o c K p one one zero zero one)
      (exactValue q o Y) (Y*two) (unit s) := by
  let T := entry (block q) o
  let V := valueTable (sndT T) q (fstT T) c
  let x := CorrectedCharacterScheduledTail.tableData V q K p one one zero zero one
  refine distance_congr (.eqRefl _) (prefix_eq q o Y) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance CorrectedCharacterWeightedTail.body reciprocalBody
      Y x (data q o) two (unit s) (unit_positive s) (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift Y)::Γ.map Fm.shift
  let w (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let U := entry (block (w q)) (w o)
  let A := valueTable (sndT U) (w q) (fstT U) (w c)
  have qs : Δ ⊢[PRAAx] w q ≐ succ (pred (w q)) := by
    simpa [w,Syn.shift,Fm.shift] using hq.shift.wk
  have os : Δ ⊢[PRAAx] lt (w o) (count (w q)) := by
    simpa [w,Syn.shift,Fm.shift,GeneratedExponentTables.subst_count] using ho.shift.wk
  have hs : Δ ⊢[PRAAx] squarePrincipal (w q) (w o) := by
    simpa [w,Syn.shift,Fm.shift,GeneratedRealCharacterDigits.subst_squarePrincipal] using hh.shift.wk
  have cs : Δ ⊢[PRAAx] le (halfTurnClock (totientT (w q)) (w s)) (w c) := by
    simpa [w,Syn.shift,Fm.shift,halfTurnClock,CharacterRootPhaseCutoffs.phasePrecisionFloor,
      GaussianRootSchedule.subst_binaryLength,CharacterCyclicRootMultiplication.cyclicProductBudget,
      CharacterRootQuarterSeparation.halfTurnDenominator,CharacterRootQuarterSeparation.halfTurnPrecision,
      CharacterRootQuarterFactors.separationFactor,CharacterRootWrappedProduct.wrapBudget,
      CharacterRootQuarterProduct.fourthPowerBudget,CharacterRootPhaseCutoffs.productBudget,
      RawExponentTableProgram.subst_totientT] using hc.shift.wk
  have ks : Δ ⊢[PRAAx] le (w s) (w K) := by simpa [w,Syn.shift,Fm.shift] using hK.shift.wk
  have raw := CorrectedCharacterScheduledTail.body_at (Γ := Δ) A (w q) (w K) (w p) one one zero zero one i
  have ch := ChangedLevelCharacterSamples.table_sample_at (w q) (w o) (w c) (succ i) qs
  have read := raw.eqTrans (qmul_congr ch (.eqRefl _))
  have h := distance_congr read.eqSymm (reciprocal_body_at (w q) (w o) i).eqSymm (.eqRefl _) (.eqRefl _)
    (row_distance (w q) (w o) (w c) (w K) (w p) (w s) i qs os hs cs ks)
  simpa only [Δ,i,x,T,V,U,A,data,w,Syn.shift,CorrectedCharacterScheduledTail.subst_tableData,
    subst_valueTable,subst_entry,subst_block,subst_fstT,subst_sndT,subst_pairT,
    two,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,subst_unit] using h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealRawPrefix
