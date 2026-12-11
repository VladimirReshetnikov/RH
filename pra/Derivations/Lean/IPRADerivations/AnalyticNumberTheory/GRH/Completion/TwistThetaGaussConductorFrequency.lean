import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedCharacterKernelWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussQuadraticFrequency

/-! A nonunit frequency at the retained conductor cancels by an actual
unit from the proper divisor kernel, lifted to the full quadratic twist. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussConductorFrequency

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (two_le_of_ne)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small crt_reduced_inv)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.Order (gcd_pos_right phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le' dvd_of_eq' eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelExponentPacketValidity (sourceDigit_read)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootObservation (rootSample rootSample_canonical)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationDenominator separationPrecision separation_denominator_positive root_sample_lower)
open CrtResidueDecode (decode decode_coordinates)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GeneratedExponentTables (count block block_entry subst_count)
open JacobiCharacter (congr_argument prime_parts)
open RawExponentTableProgram (totientT subst_totientT)
open RetainedCharacterColumnSeparation (sample_unit_root)
open RetainedCharacterCycle (modulus_at_least_two packet_exponent_lt)
open RetainedCharacterKernelWitness (kernelWitness selected_kernel_witness)
open RetainedCharacterUnitExponent (exponent exponent_residue)
open RetainedCyclicCharacter (scaled_remainder)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaGaussFrequency (frequencySum)
open TwistThetaGaussQuadraticFrequency (fixes_frequency_product)
open TwistThetaGaussStabilizer (stabilized_frequency_bound)
open TwistThetaPairExpansion (signedPoint)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frequencyDivisor (q k : PTm n) : PTm n := quo q (gcd k q)

private theorem subst_frequencyDivisor {m : ℕ} (σ : Fin n → PTm m) (q k : PTm n) :
    Syn.subst σ (frequencyDivisor q k) = frequencyDivisor (Syn.subst σ q) (Syn.subst σ k) := by
  simp only [frequencyDivisor, quo, subst_ap2, subst_gcd']

private theorem divisor_proper (q k : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hn : Γ ⊢[PRAAx] neg (gcd k q ≐ one)) :
    let m := frequencyDivisor q k
    Γ ⊢[PRAAx] (m ≐ succ (pred m)) ⋏ dvd m q ⋏ lt m q := by
  intro m
  let g := gcd k q
  have hg := gcd_pos_right (a := k) hq
  have divide := (gcd_dvd_at hg).andE₂
  have split : Γ ⊢[PRAAx] q ≐ g*m := eq_of_dvd' hg divide
  have hpos : Γ ⊢[PRAAx] le one m := Division.le_quo_of_mul_le hg
    (le_congr (Common.mul_one_right g).eqSymm (.eqRefl q) (dvd_le' hg divide hq))
  have hm := Common.pos_of_one_le hpos
  have large := two_le_of_ne (Common.one_le_of_pos hg) hn
  have strict := lt_congr (one_mul m) split.eqSymm (Order.mul_lt_mul_right hpos large)
  exact .andI hm (.andI (dvd_of_eq' hm (split.eqTrans (mul_comm g m))) strict)

private theorem divisor_fixes (q k u : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hm : Γ ⊢[PRAAx] frequencyDivisor q k ≐ succ (pred (frequencyDivisor q k)))
    (hr : Γ ⊢[PRAAx] rem u (frequencyDivisor q k) ≐ rem one (frequencyDivisor q k)) :
    Γ ⊢[PRAAx] rem (k*u) q ≐ rem k q := by
  let g := gcd k q
  let m := frequencyDivisor q k
  let b := quo k g
  have hg := gcd_pos_right (a := k) hq
  have kSplit : Γ ⊢[PRAAx] k ≐ g*b := eq_of_dvd' hg (gcd_dvd_at hg).andE₁
  have qSplit : Γ ⊢[PRAAx] q ≐ m*g := (eq_of_dvd' hg (gcd_dvd_at hg).andE₂).eqTrans (mul_comm _ _)
  have first : Γ ⊢[PRAAx] rem (k*u) q ≐ g*rem (b*u) m :=
    (congrAp2 remF ((congrMul kSplit (.eqRefl u)).eqTrans (mul_assoc _ _ _)) qSplit).eqTrans
      (scaled_remainder m g (b*u) (Common.one_le_of_pos hm) (Common.one_le_of_pos hg))
  have last : Γ ⊢[PRAAx] rem k q ≐ g*rem b m :=
    (congrAp2 remF kSplit qSplit).eqTrans
      (scaled_remainder m g b (Common.one_le_of_pos hm) (Common.one_le_of_pos hg))
  have reduce := (rem_mul_congr2 hm (.eqRefl (rem b m)) hr).eqTrans
    (congrAp2 remF (Common.mul_one_right b) (.eqRefl m))
  exact first.eqTrans ((congrMul (.eqRefl g) reduce).eqTrans last.eqSymm)

private theorem prime_at_identity (d v : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hv : Γ ⊢[PRAAx] rem v d ≐ rem one d) : Γ ⊢[PRAAx] primeCharacter d v ≐ qone := by
  have parts := prime_parts d one hd
  have congr := congr_argument (Common.pos_of_two_le hd.andE₁) hv
  have pos : Γ ⊢[PRAAx] JacobiCharacter.positive d v ≐ one := by
    refine congr.andE₁.eqTrans (parts.andE₁.eqTrans ?_)
    rw [inst2_quadP]
    exact (congrMul (eqb_of_eq (gcd_one_left d)) (qc_rb_one hd.andE₁)).eqTrans (one_mul one)
  have neg : Γ ⊢[PRAAx] JacobiCharacter.negative d v ≐ zero := by
    refine congr.andE₂.eqTrans (parts.andE₂.eqTrans ?_)
    rw [inst2_quadM]
    exact mul_eq_zero_of_right ((congrMonus (.eqRefl one) (qc_rb_one hd.andE₁)).eqTrans (monus_self _))
  have sign : Γ ⊢[PRAAx] primeCharacter d v ≐ signedPoint one zero := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [pos, neg]
  exact sign.eqTrans RationalGaussianEmbedding.embed_one

private theorem stabilizer_from_kernel (q o d c p k u s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hm : Γ ⊢[PRAAx] frequencyDivisor q k ≐ succ (pred (frequencyDivisor q k)))
    (hu : Γ ⊢[PRAAx] lt u q) (hU : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hr : Γ ⊢[PRAAx] rem u (frequencyDivisor q k) ≐ rem one (frequencyDivisor q k))
    (he : Γ ⊢[PRAAx] neg (exponent q o u ≐ zero))
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT q)) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] bounded (frequencySum q o d c p k)
      ((q*d)*(pw (num 3) (num 8)*cyclicProductBudget)*separationDenominator (totientT q)) (unit s) := by
  let v := decode q d u (rem one d)
  let h := totientT q
  let T := entry (block q) o
  let e := monus (entry (sndT T) (rem v q)) one
  let z := rootSample c h e
  have dp := Common.pos_of_two_le hd.andE₁
  have reads := decode_coordinates q d u (rem one d) hq hd.andE₁ hcop hu (rem_lt' dp one)
  have left := reads.andE₂.andE₁
  have right := reads.andE₂.andE₂
  have cq := (congrGcd left (.eqRefl q)).eqTrans hU
  have cd := (congrGcd right (.eqRefl d)).eqTrans ((gcd_rem dp one).eqTrans (gcd_one_left d))
  have unitV := crt_reduced_inv hq dp cq cd
  have same : Γ ⊢[PRAAx] rem v q ≐ rem u q := left.eqTrans (rem_small hq hu).eqSymm
  have fixQ := (rem_mul_congr2 hq (.eqRefl (rem k q)) same).eqTrans (divisor_fixes q k u hq hm hr)
  have fixD := (rem_mul_congr2 dp (.eqRefl (rem k d)) right).eqTrans
    (congrAp2 remF (Common.mul_one_right k) (.eqRefl d))
  have fixed := fixes_frequency_product q d k v hq dp hcop fixQ fixD
  have root := sample_unit_root q o c v (modulus_at_least_two q o hq ho)
    ((gcd_rem hq v).eqSymm.eqTrans cq) ho
  have coeff : Γ ⊢[PRAAx] nativeTwist q o d c v ≐ z :=
    (qmul_congr (prime_at_identity d v hd right) root).eqTrans
      ((qmul_commutative qone z).eqTrans (qmul_one_right z (rootSample_canonical c h e)))
  have eRead := (congrMonus (sourceDigit_read q o (rem v q) ho (rem_lt' hq v)) (.eqRefl one)).eqTrans
    (exponent_residue q o v u same)
  have ene : Γ ⊢[PRAAx] neg (e ≐ zero) := .impI (he.wk.impE (eRead.wk.eqSymm.eqTrans Prf.hyp0))
  have order : Γ ⊢[PRAAx] fstT T ≐ h := (congrFst (block_entry q o ho)).eqTrans (fst_pair _ _)
  have eLive : Γ ⊢[PRAAx] lt e h :=
    lt_congr (.eqRefl _) order (packet_exponent_lt q o (rem v q) hq ho (rem_lt' hq v))
  have hh : Γ ⊢[PRAAx] le one h := Common.one_le_of_pos (phi_pos hq)
  have apart := lower_congr (qsub_congr coeff (.eqRefl qone)).eqSymm (.eqRefl _) (.eqRefl _)
    (root_sample_lower c h e s hh (OrderTactics.one_le_of_ne_zero ene) eLive hs hc)
  exact stabilized_frequency_bound q o d c p k v s (separationDenominator h)
    hq ho hd hodd unitV fixed hc (separation_denominator_positive h hh) apart

private theorem subst_separation_precision {m : ℕ} (σ : Fin n → PTm m) (H : PTm n) :
    Syn.subst σ (separationPrecision H) = separationPrecision (Syn.subst σ H) := by
  simp only [separationPrecision, GaussianRootSchedule.subst_binaryLength, PTm.subst_mul, PTm.subst_add,
    CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterFactors.separationFactor,
    CharacterRootQuarterProduct.fourthPowerBudget, CharacterRootComplement.complementProductBudget,
    CharacterRootPhaseCutoffs.productBudget, two, one, PTm.subst_succ, PTm.subst_zero, pw, subst_ap2, PTm.subst_num]

/-- A frequency that shares a factor with the actual selected conductor
has a quantitative dyadic cancellation bound in the native twist DFT. -/
theorem conductor_nonunit_frequency_bound (Q target d c p k s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hn : Γ ⊢[PRAAx] neg (gcd k (conductor Q target) ≐ one))
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    Γ ⊢[PRAAx] bounded (frequencySum q o d c p k)
      ((q*d)*(pw (num 3) (num 8)*cyclicProductBudget)*separationDenominator (totientT q)) (unit s) := by
  intro q o
  let m := frequencyDivisor q k
  have selected := selected_induces Q target hQ ht
  have qPos := Common.pos_of_one_le selected.andE₁
  have oLive := selected.andE₂.andE₂.andE₁
  have proper := divisor_proper q k qPos hn
  have mPos := proper.andE₁
  have w := selected_kernel_witness Q target m hQ ht mPos proper.andE₂.andE₁ proper.andE₂.andE₂
  refine .exE w ?_
  ipra_wk [qPos, oLive, hd, hodd, hcop, mPos, hs, hc] using
    [subst_count, LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, par, subst_gcd', subst_totientT,
      subst_separation_precision, phasePrecisionFloor, subst_ap1, subst_ap2]
  let sh (r : PTm n) := Syn.shift r
  let u : PTm (n+1) := var 0
  let W := lt u (sh q) ⋏ ((gcd u (sh q) ≐ one) ⋏
    ((rem u (sh m) ≐ rem one (sh m)) ⋏ neg (exponent (sh q) (sh o) u ≐ zero)))
  have values : W :: Γ.map Fm.shift ⊢[PRAAx] W := Prf.hyp0
  have mr := values.andE₂.andE₂.andE₁
  simp only [m, sh, Syn.shift, subst_frequencyDivisor] at mPos mr
  have bound := stabilizer_from_kernel (sh q) (sh o) (sh d) (sh c) (sh p) (sh k) u (sh s)
    qPos oLive hd hodd hcop mPos values.andE₁ values.andE₂.andE₁ mr values.andE₂.andE₂.andE₂ hs hc
  simpa only [Fm.shift, sh, Syn.shift, GaussianRationalMetric.subst_bounded, TwistThetaGaussFrequency.frequencySum,
    GaussianRationalFiniteSum.subst_sum, TwistThetaGaussPermutation.data, subst_pairT, PTm.subst_mul, PTm.subst_add,
    cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget,
    CharacterRootComplement.complementProductBudget, separationDenominator, CharacterRootQuarterSeparation.halfTurnDenominator,
    CharacterRootQuarterFactors.separationFactor, subst_totientT, pw, subst_ap2, PTm.subst_num, unit,
    two, one, PTm.subst_succ, PTm.subst_zero] using bound

#print axioms conductor_nonunit_frequency_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussConductorFrequency
