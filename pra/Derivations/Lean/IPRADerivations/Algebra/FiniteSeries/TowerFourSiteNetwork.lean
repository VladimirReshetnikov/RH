import IPRADerivations.Algebra.FiniteSeries.TowerSourceOriginalPacket
import IPRADerivations.Algebra.FiniteSeries.CutBelow
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarResidueValuation
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ValuationFloor

/-! # Concrete Four-Site Network Series, Modular-to-Valuation Readout, and Selector Cost

Completes Change 10 (`TowerReadFour`, `sections/rh_order.tex`) in iPRA outside `GRH/` with zero
`GRH/` imports and zero custom axioms:

1. **Concrete Unconditional Four-Site Packet & Series (`FourSiteConcreteNetwork`)**:
   Constructs the explicit modulus-`3^8`, width-`32` packet `(fourSiteRelation, fourSiteUniformizer)`
   for `Φ₅(Y)^8 - 3 = 0` with `U₀ = V = basis (3^8) 32 0`, together with the concrete prefactor
   and exponent series `fourSiteConcreteWd`, `fourSiteConcreteExponent`, and `fourSiteConcreteJet`.
   Eliminates all free table and unit-inverse hypotheses from
   `TowerFourSiteAllWords.four_site_all35_normalized_read_p3_H5`, proving unconditional all-35-word,
   all-32-coordinate normalized reads (`four_site_concrete_all35_read`) and their monic-presentation
   isomorphism transport (`four_site_concrete_monic_iso_all35_read`).
2. **Modular Read to Rational `3`-adic Valuation (`FourSiteValuationReadout`)**:
   Applies `ScalarResidueValuation` directly to the modular four-site read (`4374 = 2 · 3^7` on the
   4 routed words `{8, 76, 140, 400}`, `0` on the remaining 31 words) to derive exact valuation
   `value 3 (fourSiteTarget j) = -1` on routed words, `atLeast 3 0` on nonrouted words, and
   `atLeast 3 (-fourSiteEdge j)` uniformly across all 35 words (`four_site_target_valuations`).
3. **Selector Run and Negative Price Verification (`FourSiteSelectorCost`)**:
   Feeds the computed four-site restriction (`fourSiteTarget j`, and unconditionally word `(3,1,0,0)`
   at `j = 8`, address `2508`) through `ShiftPrice.recover_price`, `ValuationFloor.selector_floor`,
   `ValuationFloor.selector_strict_floor`, and `ValuationFloor.priced_product_floor` at the inert-`3`
   scales `(D, I, C) = (8, 8, 4)`, certifying the negative selector price `ℓ = -2` (unrounded tariff)
   and sharp floor `ℓ = -1` (strict tariff) (`four_site_routed_selector_price`,
   `four_site_word_3100_selector_price`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation subst_generatorRelation generator_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales
  (scales subst_scales inertDegree inert inert_square)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalArithmetic
  (multiply subst_multiply negative subst_negative select subst_select select_zero select_one)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions (unitWeight subst_unitWeight)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero value)
open LeanProofs.IPRA.Analysis.RationalPrimeSumFloor (atLeast)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
  (scalarResidue subst_scalarResidue scalar_residue_lt scalar_residue_product nat_integral
   cleared_value_of_scalar_residue cleared_atLeast_of_scalar_residue)
open LeanProofs.IPRA.Analysis.GradedExponential
  (shiftPrice clearedEstimate recover_price selectorTariff selector_floor selector_strict_floor
   priced_product_floor)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' dvd_mul' eq_of_dvd' dvd_of_eq')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem num_lt_of_lt (a b : ℕ) (h : a < b) :
    Γ ⊢[PRAAx] lt (num a : PTm n) (num b) :=
  OrderTactics.num_le_num (a := a + 1) (b := b) h

/-! ## Section 1: Concrete Unconditional Four-Site Packet and Series -/

section FourSiteConcreteNetwork

/-- Double-precision four-site modulus `q = 3^8 = 6561`. -/
def fourSiteModulus {n : ℕ} : PTm n := pw three (num 8)

/-- Polynomial sequence buffer length `34 > 32 + 1` for `Φ₅(Y)`. -/
def fourSitePolyLen {n : ℕ} : PTm n := num 34

/-- Canonical scalar unit vector `basis (3^8) 32 0` (independent of relation `R`). -/
def fourSiteUnitVec {n : ℕ} : PTm n := basis fourSiteModulus (num 32) zero

/-- Concrete monic generator relation for `(ℤ/3^8)[Y]/(Φ₅(Y)^8 - 3)`. -/
def fourSiteRelation [Coefficients] {n : ℕ} : PTm n :=
  generatorRelation fourSiteModulus (num 32)
    (substitutionVector fourSiteModulus (num 32) fourSitePolyLen
      (cyclotomic5Seq fourSitePolyLen) (num 8)
      (coeffScale fourSiteModulus (num 32) three fourSiteUnitVec))

/-- Concrete uniformizer `X = Φ₅(Y)` in the four-site degree-`32` algebra. -/
def fourSiteUniformizer [Coefficients] {n : ℕ} (S : PTm n) : PTm n :=
  packedEval fourSiteModulus (num 32) fourSiteRelation S
    (basis fourSiteModulus (num 32) one) (succ four) (cyclotomic5Seq fourSitePolyLen)

/-- Concrete modular prefactor scalar `w_c(e) = Res_{3^8}(W(e))` on word index `e`. -/
def fourSiteWc (e : PTm n) : PTm n :=
  scalarResidue three (num 8) (fourSitePrefactor e)

/-- Concrete modular coupling+error scalar `a_c(e)` (`Res_{3^8}(-1/25)` on routed words,
`Res_{3^8}(3 · error(e))` on nonrouted words). -/
def fourSiteAc (e : PTm n) : PTm n :=
  select (fourSiteEdge e)
    (scalarResidue three (num 8) (multiply (natCode three) (fourSiteError e)))
    (scalarResidue three (num 8) (negative (unitWeight (natCode one) (num 25))))

/-- Sequence body for the unpacked prefactor table `e ↦ w_c(e) • X^4`. -/
def fourSiteRawWBody [Coefficients] : PTm 2 :=
  coeffScale fourSiteModulus (num 32) (fourSiteWc (var 0)) (var 1)

/-- Unpacked prefactor table of length `wordBlock 4 4 = 625`. -/
def fourSiteRawW [Coefficients] (S : PTm n) : PTm n :=
  sequence fourSiteRawWBody (wordBlock four four)
    (coeffPower fourSiteModulus (num 32) fourSiteRelation S (fourSiteUniformizer S) four)

/-- Sequence body for the unpacked exponent table `e ↦ a_c(e) • 1`. -/
def fourSiteRawABody [Coefficients] : PTm 2 :=
  coeffScale fourSiteModulus (num 32) (fourSiteAc (var 0)) (var 1)

/-- Unpacked exponent table of length `wordBlock 4 4 = 625`. -/
def fourSiteRawA [Coefficients] (S : PTm n) : PTm n :=
  sequence fourSiteRawABody (wordBlock four four)
    (coeffUnit fourSiteModulus (num 32) fourSiteRelation S)

/-- Concrete packed degree-`4` prefactor perturbation `W_d` vanishing below block `4`. -/
def fourSiteConcreteWd [Coefficients] (S : PTm n) : PTm n :=
  cutBelow fourSiteModulus (num 32) (wordLength four four)
    (wordTable four four fourSiteModulus (num 32) (fourSiteRawW S))
    (wordBlock four four * four)

/-- Concrete packed degree-`4` exponent jet `A` vanishing below block `4`. -/
def fourSiteConcreteExponent [Coefficients] (S : PTm n) : PTm n :=
  cutBelow fourSiteModulus (num 32) (wordLength four four)
    (wordTable four four fourSiteModulus (num 32) (fourSiteRawA S))
    (wordBlock four four * four)

/-- Concrete packed four-site product jet `(1 + W_d) · jetExponential(A)` at `m = 2`. -/
def fourSiteConcreteJet [Coefficients] (S : PTm n) : PTm n :=
  let N := wordLength four four
  jetMul fourSiteModulus (num 32) fourSiteRelation S N
    (jetAdd fourSiteModulus (num 32) N
      (jetUnit fourSiteModulus (num 32) fourSiteRelation S N) (fourSiteConcreteWd S))
    (jetExponential three (num 8) (num 32) fourSiteRelation S (fourSiteUniformizer S) four N
      (fourSiteConcreteExponent S) two)

theorem subst_fourSiteModulus {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (fourSiteModulus : PTm n) = fourSiteModulus := by
  simp [fourSiteModulus, three, pw]

theorem subst_fourSitePolyLen {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (fourSitePolyLen : PTm n) = fourSitePolyLen := by
  simp [fourSitePolyLen]

theorem subst_fourSiteUnitVec {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (fourSiteUnitVec : PTm n) = fourSiteUnitVec := by
  simp [fourSiteUnitVec, subst_basis, subst_fourSiteModulus]

theorem subst_fourSiteRelation [Coefficients] {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (fourSiteRelation : PTm n) = fourSiteRelation := by
  simp [fourSiteRelation, subst_generatorRelation, subst_substitutionVector,
    subst_fourSiteModulus, subst_fourSitePolyLen, subst_cyclotomic5Seq,
    subst_coeffScale, subst_fourSiteUnitVec, three]

theorem subst_fourSiteUniformizer [Coefficients] {m : ℕ} (σ : Fin n → PTm m) (S : PTm n) :
    Syn.subst σ (fourSiteUniformizer S) = fourSiteUniformizer (Syn.subst σ S) := by
  simp [fourSiteUniformizer, subst_packedEval, subst_fourSiteModulus, subst_fourSiteRelation,
    subst_basis, subst_fourSitePolyLen, subst_cyclotomic5Seq, four]

theorem subst_fourSiteWc {m : ℕ} (σ : Fin n → PTm m) (e : PTm n) :
    Syn.subst σ (fourSiteWc e) = fourSiteWc (Syn.subst σ e) := by
  simp [fourSiteWc, subst_scalarResidue, subst_fourSitePrefactor, three]

theorem subst_fourSiteAc {m : ℕ} (σ : Fin n → PTm m) (e : PTm n) :
    Syn.subst σ (fourSiteAc e) = fourSiteAc (Syn.subst σ e) := by
  simp [fourSiteAc, subst_select, subst_fourSiteEdge, subst_scalarResidue,
    subst_multiply, subst_natCode, subst_fourSiteError,
    subst_negative, subst_unitWeight, three]

theorem subst_fourSiteConcreteJet [Coefficients] {m : ℕ} (σ : Fin n → PTm m) (S : PTm n) :
    Syn.subst σ (fourSiteConcreteJet S) = fourSiteConcreteJet (Syn.subst σ S) := by
  simp [fourSiteConcreteJet, fourSiteConcreteWd, fourSiteConcreteExponent,
    fourSiteRawW, fourSiteRawA, subst_jetMul, subst_jetAdd, subst_jetUnit,
    subst_jetExponential, subst_cutBelow, subst_wordTable, subst_sequence,
    subst_coeffPower, subst_coeffUnit, subst_fourSiteModulus, subst_fourSiteRelation,
    subst_fourSiteUniformizer, subst_wordLength, subst_wordBlock, three, four]

private theorem four_site_q_ge_two : Γ ⊢[PRAAx] le two (fourSiteModulus : PTm n) := by
  dsimp only [fourSiteModulus]
  exact le_congr (.eqRefl two) four_site_3_pow_8.eqSymm
    (le_trans (OrderTactics.num_le_num (a := 2) (b := 81) (by omega))
      (le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left (num 81) (Order.succ_le_succ (zero_le (num 80))))))

/-- Unconditional relation bound, uniformizer power `X^8 = 3 • U₀`, and unit-inverse identity
`U₀ · U₀ = 1` for the concrete four-site packet `(fourSiteRelation, fourSiteUniformizer)`. -/
theorem four_site_concrete_packet [Coefficients] [ModularCoefficients] [MonicCoefficients]
    [CoordinateCoefficients] [PackedMonicCoefficients] (S S0 T T₀ S₂ : PTm n) :
    Γ ⊢[PRAAx]
      lt (fourSiteRelation : PTm n) (pw fourSiteModulus (num 32)) ⋏
      coeffPower fourSiteModulus (num 32) fourSiteRelation S (fourSiteUniformizer S) (num 8) ≐
        coeffScale fourSiteModulus (num 32) three fourSiteUnitVec ⋏
      coeffMul fourSiteModulus (num 32) fourSiteRelation S fourSiteUnitVec fourSiteUnitVec ≐
        coeffUnit fourSiteModulus (num 32) fourSiteRelation S := by
  let q : PTm n := fourSiteModulus
  let R : PTm n := fourSiteRelation
  have hq2 : Γ ⊢[PRAAx] le two q := four_site_q_ge_two
  have hq_pos : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_two_le hq2
  have hF1 : Γ ⊢[PRAAx] le one (num 32 : PTm n) := OrderTactics.one_le_num (k := 32) (by omega)
  have hR_lt : Γ ⊢[PRAAx] lt R (pw q (num 32)) :=
    generator_relation_lt q (num 32) _ (Common.one_le_of_pos hq_pos)
  have hunit_eq : Γ ⊢[PRAAx] coeffUnit q (num 32) R S ≐ fourSiteUnitVec :=
    MonicCoefficients.unit_basis q (num 32) R S hq2 hF1 hR_lt
  have hp0 : Γ ⊢[PRAAx] coeffPower q (num 32) R S zero zero ≐ coeffUnit q (num 32) R S :=
    coeff_power_zero q (num 32) R S zero
  have hunit_red : Γ ⊢[PRAAx] coeffScale q (num 32) one (coeffUnit q (num 32) R S) ≐
      coeffUnit q (num 32) R S :=
    (scalar_right_congr q (num 32) one hp0.eqSymm).eqTrans
      ((one_fixes_power q (num 32) R S zero zero hq2 hF1 hR_lt).eqTrans hp0)
  have hunit_sq : Γ ⊢[PRAAx]
      coeffMul q (num 32) R S (coeffUnit q (num 32) R S) (coeffUnit q (num 32) R S) ≐
      coeffUnit q (num 32) R S :=
    (MonicCoefficients.monic_unit_action q (num 32) R S (coeffUnit q (num 32) R S) hq2 hF1 hR_lt).eqTrans
      hunit_red
  have hinv : Γ ⊢[PRAAx] coeffMul q (num 32) R S fourSiteUnitVec fourSiteUnitVec ≐
      coeffUnit q (num 32) R S :=
    (mul_pair_congr q (num 32) R S hunit_eq.eqSymm hunit_eq.eqSymm).eqTrans hunit_sq
  have hsize : Γ ⊢[PRAAx] lt (succ (num 32)) (fourSitePolyLen : PTm n) := by
    dsimp only [fourSitePolyLen]
    have h33 : Γ ⊢[PRAAx] (num 33 : PTm n) ≐ succ (num 32) := by apply deriveNat; ipra_simps; norm_num
    exact lt_congr h33 (.eqRefl _) (num_lt_of_lt 33 34 (by omega))
  have hpkt := four_site_tower_packet_p3_H5 fourSitePolyLen S S0 T T₀ fourSiteUnitVec fourSiteUnitVec S₂
    hsize hinv
  exact .andI hpkt.andE₁ (.andI hpkt.andE₂.andE₁ hinv)

private theorem four_site_routed_not_balanced {j : PTm n}
    (hr : Γ ⊢[PRAAx] fourSiteRouted j) :
    Γ ⊢[PRAAx] neg (j ≐ num 60) ⋏ neg (j ≐ c252) ⋏ neg (j ≐ c156) := by
  have check_ne (a b : PTm n)
      (hlt : ∀ {Ξ : List (Fm PTm n)}, Ξ ⊢[PRAAx] lt a b ⋎ lt b a) :
      ∀ {Δ : List (Fm PTm n)}, (Δ ⊢[PRAAx] j ≐ a) → (Δ ⊢[PRAAx] neg (j ≐ b)) := by
    intro Δ hja
    refine .impI ?_
    have hab : ((j ≐ b) :: Δ) ⊢[PRAAx] a ≐ b := hja.wk.eqSymm.eqTrans Prf.hyp0
    exact .orE (hlt (Ξ := (j ≐ b) :: Δ))
      (lt_irrefl b _ (lt_congr hab.wk (.eqRefl b) Prf.hyp0))
      (lt_irrefl b _ (lt_congr (.eqRefl b) hab.wk Prf.hyp0))
  have e140 : ∀ {Ξ : List (Fm PTm n)}, Ξ ⊢[PRAAx] (num 140 : PTm n) ≐ c140 := by
    intro Ξ; unfold c140; apply deriveNat; ipra_simps; norm_num
  have e400 : ∀ {Ξ : List (Fm PTm n)}, Ξ ⊢[PRAAx] (num 400 : PTm n) ≐ c400 := by
    intro Ξ; unfold c400; apply deriveNat; ipra_simps; norm_num
  have e252 : ∀ {Ξ : List (Fm PTm n)}, Ξ ⊢[PRAAx] (num 252 : PTm n) ≐ c252 := by
    intro Ξ; unfold c252; apply deriveNat; ipra_simps; norm_num
  have e156 : ∀ {Ξ : List (Fm PTm n)}, Ξ ⊢[PRAAx] (num 156 : PTm n) ≐ c156 := by
    intro Ξ; unfold c156; apply deriveNat; ipra_simps; norm_num
  have h60 : Γ ⊢[PRAAx] neg (j ≐ num 60) :=
    .orE hr (check_ne (num 8) (num 60) (.orI₁ (num_lt_of_lt 8 60 (by omega))) Prf.hyp0)
      (.orE Prf.hyp0 (check_ne (num 76) (num 60) (.orI₂ (num_lt_of_lt 60 76 (by omega))) Prf.hyp0)
        (.orE Prf.hyp0 (check_ne c140 (num 60) (.orI₂ (lt_congr (.eqRefl _) e140 (num_lt_of_lt 60 140 (by omega)))) Prf.hyp0)
          (check_ne c400 (num 60) (.orI₂ (lt_congr (.eqRefl _) e400 (num_lt_of_lt 60 400 (by omega)))) Prf.hyp0)))
  have h252 : Γ ⊢[PRAAx] neg (j ≐ c252) :=
    .orE hr (check_ne (num 8) c252 (.orI₁ (lt_congr (.eqRefl _) e252 (num_lt_of_lt 8 252 (by omega)))) Prf.hyp0)
      (.orE Prf.hyp0 (check_ne (num 76) c252 (.orI₁ (lt_congr (.eqRefl _) e252 (num_lt_of_lt 76 252 (by omega)))) Prf.hyp0)
        (.orE Prf.hyp0 (check_ne c140 c252 (.orI₁ (lt_congr e140 e252 (num_lt_of_lt 140 252 (by omega)))) Prf.hyp0)
          (check_ne c400 c252 (.orI₂ (lt_congr e252 e400 (num_lt_of_lt 252 400 (by omega)))) Prf.hyp0)))
  have h156 : Γ ⊢[PRAAx] neg (j ≐ c156) :=
    .orE hr (check_ne (num 8) c156 (.orI₁ (lt_congr (.eqRefl _) e156 (num_lt_of_lt 8 156 (by omega)))) Prf.hyp0)
      (.orE Prf.hyp0 (check_ne (num 76) c156 (.orI₁ (lt_congr (.eqRefl _) e156 (num_lt_of_lt 76 156 (by omega)))) Prf.hyp0)
        (.orE Prf.hyp0 (check_ne c140 c156 (.orI₁ (lt_congr e140 e156 (num_lt_of_lt 140 156 (by omega)))) Prf.hyp0)
          (check_ne c400 c156 (.orI₂ (lt_congr e156 e400 (num_lt_of_lt 156 400 (by omega)))) Prf.hyp0)))
  exact .andI h60 (.andI h252 h156)

private theorem four_site_edge_cases (j : PTm n) :
    Γ ⊢[PRAAx]
      (fourSiteRouted j ⟶ fourSiteEdge j ≐ one) ⋏
      (neg (fourSiteRouted j) ⟶ fourSiteEdge j ≐ zero) := by
  refine .andI (.impI ?_) (.impI ?_)
  · let Δr : List (Fm PTm n) := fourSiteRouted j :: Γ
    have hr : Δr ⊢[PRAAx] fourSiteRouted j := Prf.hyp0
    unfold fourSiteEdge
    ipra_cases (eq_or_ne j (num 8)) as [h8, hne8] with [hr]
    · exact select_one _ _ _ (eqb_of_eq h8)
    · ipra_rw [select_zero _ _ _ (eqb_of_ne hne8)] using [subst_select]
      ipra_cases (eq_or_ne j (num 76)) as [h76, hne76] with [hr, hne8]
      · exact select_one _ _ _ (eqb_of_eq h76)
      · ipra_rw [select_zero _ _ _ (eqb_of_ne hne76)] using [subst_select]
        ipra_cases (eq_or_ne j c140) as [h140, hne140] with [hr, hne8, hne76]
        · exact select_one _ _ _ (eqb_of_eq h140)
        · ipra_rw [select_zero _ _ _ (eqb_of_ne hne140)] using [subst_select]
          ipra_cases (eq_or_ne j c400) as [h400, hne400] with [hr, hne8, hne76, hne140]
          · exact select_one _ _ _ (eqb_of_eq h400)
          · have h1 := Prf.orE hr (Prf.botE _ (hne8.wk.impE Prf.hyp0)) Prf.hyp0
            have h2 := Prf.orE h1 (Prf.botE _ (hne76.wk.impE Prf.hyp0)) Prf.hyp0
            have h3 := Prf.orE h2 (Prf.botE _ (hne140.wk.impE Prf.hyp0)) Prf.hyp0
            exact Prf.botE _ (hne400.impE h3)
  · let Δn : List (Fm PTm n) := neg (fourSiteRouted j) :: Γ
    have hne8 : Δn ⊢[PRAAx] neg (j ≐ num 8) := .impI (Prf.hyp0.wk.impE (.orI₁ Prf.hyp0))
    have hne76 : Δn ⊢[PRAAx] neg (j ≐ num 76) := .impI (Prf.hyp0.wk.impE (.orI₂ (.orI₁ Prf.hyp0)))
    have hne140 : Δn ⊢[PRAAx] neg (j ≐ c140) := .impI (Prf.hyp0.wk.impE (.orI₂ (.orI₂ (.orI₁ Prf.hyp0))))
    have hne400 : Δn ⊢[PRAAx] neg (j ≐ c400) := .impI (Prf.hyp0.wk.impE (.orI₂ (.orI₂ (.orI₂ Prf.hyp0))))
    unfold fourSiteEdge
    ipra_rw [select_zero _ _ _ (eqb_of_ne hne8)] using [subst_select]
    ipra_rw [select_zero _ _ _ (eqb_of_ne hne76)] using [subst_select]
    ipra_rw [select_zero _ _ _ (eqb_of_ne hne140)] using [subst_select]
    exact select_zero _ _ _ (eqb_of_ne hne400)

private theorem four_site_wc_ac_specs (j : PTm n) (hw : Γ ⊢[PRAAx] word four four j four) :
    let q := fourSiteModulus
    Γ ⊢[PRAAx]
      (fourSiteRouted j ⟶
        rem (fourSiteWc j) q ≐ zero ⋏
        rem (fourSiteAc j) q ≐ rem (pred q * c2362) q) ⋏
      (neg (fourSiteRouted j) ⟶
        dvd (pw three four) (pw three four * fourSiteWc j + pw three three * fourSiteAc j)) := by
  intro q
  have hposq : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_pw (Common.succ_pos two) (num 8)
  have hed := four_site_edge_cases (Γ := Γ) j
  have hid := four_site_all35_error_and_target_identities j hw
  refine .andI (.impI ?_) (.impI ?_)
  · let Δr : List (Fm PTm n) := fourSiteRouted j :: Γ
    have hr : Δr ⊢[PRAAx] fourSiteRouted j := Prf.hyp0
    have hnb := four_site_routed_not_balanced hr
    have hpre0 : Δr ⊢[PRAAx] fourSitePrefactor j ≐ natCode zero := by
      unfold fourSitePrefactor
      ipra_rw [select_zero _ _ _ (eqb_of_ne hnb.andE₁)] using [subst_select]
      ipra_rw [select_zero _ _ _ (eqb_of_ne hnb.andE₂.andE₁)] using [subst_select]
      exact select_zero _ _ _ (eqb_of_ne hnb.andE₂.andE₂)
    have hwc0 : Δr ⊢[PRAAx] fourSiteWc j ≐ zero := by
      unfold fourSiteWc
      ipra_rw [hpre0] using [subst_scalarResidue]
      exact (scalar_residue_nat_rem three (num 8) zero prime_three).eqTrans (rem_zero q)
    have hwc_rem : Δr ⊢[PRAAx] rem (fourSiteWc j) q ≐ zero :=
      (congrAp2 remF hwc0 (.eqRefl q)).eqTrans (rem_zero q)
    have hed1 : Δr ⊢[PRAAx] fourSiteEdge j ≐ one := hed.andE₁.wk.impE hr
    have hac_eq : Δr ⊢[PRAAx] fourSiteAc j ≐
        scalarResidue three (num 8) (negative (unitWeight (natCode one) (num 25))) := by
      unfold fourSiteAc
      ipra_rw [hed1] using [subst_select]
      exact select_one one _ _ (.eqRefl one)
    have h25_1 : Δr ⊢[PRAAx] le one (num 25 : PTm n) := OrderTactics.one_le_num (k := 25) (by omega)
    have hnd25 : Δr ⊢[PRAAx] neg (dvd (three : PTm n) (num 25)) := by
      refine .impI ?_
      have h25eq : (dvd three (num 25) :: Δr) ⊢[PRAAx] (num 25 : PTm n) ≐ three * num 8 + one := by
        apply deriveNat; ipra_simps; norm_num
      have h1lt3 : (dvd three (num 25) :: Δr) ⊢[PRAAx] lt one (three : PTm n) :=
        OrderTactics.num_le_num (a := 2) (b := 3) (by omega)
      have hr1 := (div_mod_unique_at (Common.succ_pos two) h25eq h1lt3).andE₂
      exact succ_ne_zero (hr1.eqSymm.eqTrans Prf.hyp0)
    have hneg25 := (neg_unit_denom_residue three (num 8) one (num 25) c2362 prime_three h25_1 hnd25
      four_site_inv25_mod_6561).andE₂.eqTrans
      (congrAp2 remF (congrMul (.eqRefl _) (Common.mul_one_right c2362)) (.eqRefl q))
    have hac_lt : Δr ⊢[PRAAx] lt (fourSiteAc j) q :=
      lt_congr hac_eq.eqSymm (.eqRefl q) (scalar_residue_lt three (num 8) _ prime_three)
    have hac_rem : Δr ⊢[PRAAx] rem (fourSiteAc j) q ≐ rem (pred q * c2362) q :=
      (Division.div_mod_of_lt hposq.wk hac_lt).andE₂.eqTrans (hac_eq.eqTrans hneg25)
    exact .andI hwc_rem hac_rem
  · let Δn : List (Fm PTm n) := neg (fourSiteRouted j) :: Γ
    have hnr : Δn ⊢[PRAAx] neg (fourSiteRouted j) := Prf.hyp0
    have hed0 : Δn ⊢[PRAAx] fourSiteEdge j ≐ zero := hed.andE₂.wk.impE hnr
    have hac0 : Δn ⊢[PRAAx] fourSiteAc j ≐
        scalarResidue three (num 8) (multiply (natCode three) (fourSiteError j)) := by
      unfold fourSiteAc
      ipra_rw [hed0] using [subst_select]
      exact select_zero zero _ _ (.eqRefl zero)
    have hprod := scalar_residue_product (Γ := Δn) three (num 8) (natCode three) (fourSiteError j)
      prime_three (nat_integral three three prime_three) hid.andE₁.wk
    have h3ltq : Δn ⊢[PRAAx] lt (three : PTm n) q :=
      lt_of_lt_of_le (OrderTactics.num_le_num (a := 4) (b := 81) (by omega))
        (le_congr (.eqRefl _) four_site_3_pow_8.eqSymm
          (le_congr (Common.mul_one_right _) (.eqRefl _)
            (mul_le_mul_left (num 81) (Order.succ_le_succ (zero_le (num 80))))))
    have hsr3 : Δn ⊢[PRAAx] scalarResidue three (num 8) (natCode three) ≐ three :=
      (scalar_residue_nat_rem three (num 8) three prime_three).eqTrans
        (Division.div_mod_of_lt hposq.wk h3ltq).andE₂
    let e_r := scalarResidue three (num 8) (fourSiteError j)
    have hsr_rem : Δn ⊢[PRAAx]
        rem (scalarResidue three (num 8) (multiply (natCode three) (fourSiteError j))) q ≐
        scalarResidue three (num 8) (multiply (natCode three) (fourSiteError j)) :=
      (Division.div_mod_of_lt hposq.wk
        (scalar_residue_lt three (num 8) (multiply (natCode three) (fourSiteError j)) prime_three)).andE₂
    have hac_rem_eq : Δn ⊢[PRAAx] fourSiteAc j ≐ rem (three * e_r) q :=
      hac0.eqTrans (hsr_rem.eqSymm.eqTrans
        (hprod.eqSymm.eqTrans (congrAp2 remF (congrMul hsr3 (.eqRefl e_r)) (.eqRefl q))))
    have hq_fac : Δn ⊢[PRAAx] q ≐ three * pw three (num 7) := by
      have h8s : Δn ⊢[PRAAx] (num 8 : PTm n) ≐ succ (num 7) := by apply deriveNat; ipra_simps; norm_num
      exact (congrAp2 powF h8s (.eqRefl three)).eqTrans
        ((pw_succ three (num 7)).eqTrans (mul_comm (pw three (num 7)) three))
    have hdiv_3er := (div_mod_at (Γ := Δn) (x := three * e_r) hposq.wk).andE₁
    have hq_le : Δn ⊢[PRAAx] le (pw three (num 7) * quo (three * e_r) q) e_r := by
      ipra_cases (lt_or_le e_r (pw three (num 7) * quo (three * e_r) q)) as [hlt, hge]
        with [hdiv_3er, hq_fac]
      · have hmul3 := Order.mul_lt_mul_left (OrderTactics.one_le_num (k := 3) (by omega)) hlt
        have heq_mul : _ ⊢[PRAAx] three * (pw three (num 7) * quo (three * e_r) q) ≐ q * quo (three * e_r) q :=
          (mul_assoc three _ _).eqSymm.eqTrans (congrMul hq_fac.eqSymm (.eqRefl _))
        have hlt2 := lt_congr (.eqRefl (three * e_r)) heq_mul hmul3
        have hge2 : _ ⊢[PRAAx] le (q * quo (three * e_r) q) (three * e_r) :=
          le_congr (.eqRefl _) hdiv_3er.eqSymm (le_add_right _ _)
        exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hlt2 hge2))
      · exact hge
    let k_ac := monus e_r (pw three (num 7) * quo (three * e_r) q)
    have hac_3 : Δn ⊢[PRAAx] fourSiteAc j ≐ three * k_ac := by
      have e1 := natEq hac_rem_eq
      have e2 := natEq hdiv_3er
      have e3 := natEq hq_fac
      have e4 := natEq (eq_add_of_le hq_le)
      apply deriveNat
      simp only [k_ac, Q.mk_add, Q.mk_mul, map_add, map_mul] at e1 e2 e3 e4 ⊢
      linear_combination e1 - e2 - Groth.ι (Q.mk Δn (quo (three * e_r) q)) * e3 +
        Groth.ι (Q.mk Δn three) * e4
    have hp4_eq : Δn ⊢[PRAAx] pw (three : PTm n) four ≐ pw three three * three := pw_succ three three
    have hsum_fac : Δn ⊢[PRAAx]
        pw three four * fourSiteWc j + pw three three * fourSiteAc j ≐
        pw three four * (fourSiteWc j + k_ac) := by
      have e1 := natEq hac_3
      have e2 := natEq hp4_eq
      apply deriveNat
      simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at e1 e2 ⊢
      linear_combination Groth.ι (Q.mk Δn (pw three three)) * e1 -
        Groth.ι (Q.mk Δn k_ac) * e2
    exact dvd_of_eq' (Common.pos_pw (Common.succ_pos two) four) hsum_fac

private theorem four_site_raw_entries [Coefficients] (S j : PTm n)
    (hw : Γ ⊢[PRAAx] word four four j four) :
    let q := fourSiteModulus
    let R := fourSiteRelation
    let X := fourSiteUniformizer S
    let idx := wordIndex four four j four
    Γ ⊢[PRAAx]
      entry (fourSiteConcreteWd S) idx ≐
        coeffScale q (num 32) (fourSiteWc j) (coeffPower q (num 32) R S X four) ⋏
      entry (fourSiteConcreteExponent S) idx ≐
        coeffScale q (num 32) (fourSiteAc j) (coeffUnit q (num 32) R S) := by
  intro q R X idx
  have hj_lt : Γ ⊢[PRAAx] lt j (wordBlock four four) :=
    LeanProofs.IPRA.Foundations.KroneckerDegrees.word_bound four four j four hw (le_refl four)
  have hidx_lt : Γ ⊢[PRAAx] lt idx (wordLength four four) :=
    word_index_lt four four j four hw (le_refl four)
  have ha_le_idx : Γ ⊢[PRAAx] le (wordBlock four four * four) idx :=
    le_add_right (wordBlock four four * four) j
  have hw_keep := cut_below_keep q (num 32) (wordLength four four)
    (wordTable four four q (num 32) (fourSiteRawW S)) (wordBlock four four * four) idx
    hidx_lt ha_le_idx
  have ha_keep := cut_below_keep q (num 32) (wordLength four four)
    (wordTable four four q (num 32) (fourSiteRawA S)) (wordBlock four four * four) idx
    hidx_lt ha_le_idx
  have hw_read := word_table_read four four q (num 32) (fourSiteRawW S) j four hw (le_refl four)
  have ha_read := word_table_read four four q (num 32) (fourSiteRawA S) j four hw (le_refl four)
  have hw_seq : Γ ⊢[PRAAx] entry (fourSiteRawW S) j ≐
      coeffScale q (num 32) (fourSiteWc j) (coeffPower q (num 32) R S X four) := by
    have hEq : inst2 fourSiteRawWBody j (coeffPower q (num 32) R S X four) =
        coeffScale q (num 32) (fourSiteWc j) (coeffPower q (num 32) R S X four) := by
      unfold inst2
      simp [fourSiteRawWBody, q, R, X, subst_coeffScale, subst_fourSiteModulus,
        subst_fourSiteWc, four]
    simpa only [fourSiteRawW, hEq] using
      sequence_decode (Γ := Γ) (x := coeffPower q (num 32) R S X four) fourSiteRawWBody hj_lt
  have ha_seq : Γ ⊢[PRAAx] entry (fourSiteRawA S) j ≐
      coeffScale q (num 32) (fourSiteAc j) (coeffUnit q (num 32) R S) := by
    have hEq : inst2 fourSiteRawABody j (coeffUnit q (num 32) R S) =
        coeffScale q (num 32) (fourSiteAc j) (coeffUnit q (num 32) R S) := by
      unfold inst2
      simp [fourSiteRawABody, q, R, subst_coeffScale, subst_fourSiteModulus, subst_fourSiteAc]
    simpa only [fourSiteRawA, hEq] using
      sequence_decode (Γ := Γ) (x := coeffUnit q (num 32) R S) fourSiteRawABody hj_lt
  exact .andI (hw_keep.eqTrans (hw_read.eqTrans hw_seq))
    (ha_keep.eqTrans (ha_read.eqTrans ha_seq))

/-- **Unconditional** all-35-word, all-32-coordinate normalized read theorem for the concrete
four-site network jet `fourSiteConcreteJet S` over `(ℤ/3^8)[Y]/(Φ₅(Y)^8 - 3)` (Change 10,
`TowerReadFour`): takes **only** `word four four j four`, with zero free table or unit hypotheses. -/
theorem four_site_concrete_all35_read [Coefficients] [ModularCoefficients] [MonicCoefficients]
    [CoordinateCoefficients] [PackedMonicCoefficients]
    (S j l : PTm n) (hw : Γ ⊢[PRAAx] word four four j four) :
    let q := fourSiteModulus
    let R := fourSiteRelation
    let X := fourSiteUniformizer S
    let V := fourSiteUnitVec
    let Y := fourSiteConcreteJet S
    Γ ⊢[PRAAx]
      integral three (multiply (natCode q) (fourSiteTarget j)) ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y j l ≐
        entry (clearedScalar three four (num 32) R S (fourSiteTarget j)) l ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R S X V Y j zero ≐
        select (fourSiteEdge j) zero c4374 := by
  intro q R X V Y
  have hpkt := four_site_concrete_packet (Γ := Γ) S zero zero zero zero
  have hm : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
  let a := wordBlock (four : PTm n) four * four
  have hWd : Γ ⊢[PRAAx] jetVanish q (num 32) (wordLength four four) (fourSiteConcreteWd S) a :=
    cut_below_vanish q (num 32) (wordLength four four) _ a
  have hA : Γ ⊢[PRAAx] jetVanish q (num 32) (wordLength four four) (fourSiteConcreteExponent S) a :=
    cut_below_vanish q (num 32) (wordLength four four) _ a
  have ha_block : Γ ⊢[PRAAx] le (wordBlock four four) a :=
    le_congr (Common.mul_one_right (wordBlock four four)) (.eqRefl a)
      (mul_le_mul_left (wordBlock four four) (Common.one_le_succ three))
  have ha_two : Γ ⊢[PRAAx] lt (wordIndex four four j four) (a * two) := by
    have hlt_len : Γ ⊢[PRAAx] lt (wordIndex four four j four) (wordBlock four four * succ four) :=
      word_index_lt four four j four hw (le_refl four)
    have h58 : Γ ⊢[PRAAx] le (succ (four : PTm n)) (four * two) := by
      have he5 : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ four := by apply deriveNat; ipra_simps; norm_num
      have he8 : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ four * two := by apply deriveNat; ipra_simps; norm_num
      exact le_congr he5 he8 (OrderTactics.num_le_num (a := 5) (b := 8) (by omega))
    exact lt_of_lt_of_le hlt_len
      (le_congr (.eqRefl _) (mul_assoc (wordBlock four four) four two).eqSymm
        (mul_le_mul_left (wordBlock four four) h58))
  have hent := four_site_raw_entries S j hw
  have hspecs := four_site_wc_ac_specs j hw
  exact four_site_all35_normalized_read_p3_H5 R S X V V (fourSiteConcreteWd S)
    (fourSiteConcreteExponent S) a (fourSiteWc j) (fourSiteAc j) two j l
    hm hpkt.andE₁ hpkt.andE₂.andE₁ hpkt.andE₂.andE₂ hw hWd hA ha_block ha_two
    hent.andE₁ hent.andE₂ hspecs.andE₁ hspecs.andE₂

/-- Transport the concrete unconditional four-site jet `fourSiteConcreteJet S_tower` across any
two-sided `monic_presentation_iso` `(3^8, 32, R_alt, S_alt) ↔ (3^8, 32, fourSiteRelation, S_tower)`. -/
theorem four_site_concrete_monic_iso_all35_read [Coefficients] [ModularCoefficients]
    [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]
    (Ψ₀ : PTm 2) (R_alt S_alt S_tower X_to z₀ j l : PTm n)
    (hR_alt : Γ ⊢[PRAAx] lt R_alt (pw fourSiteModulus (num 32)))
    (root_iso :
      Γ ⊢[PRAAx] packedEval fourSiteModulus (num 32) fourSiteRelation S_tower X_to (num 32)
        (coeffPower fourSiteModulus (num 32) R_alt S_alt (basis fourSiteModulus (num 32) one) (num 32)) ≐
        coeffPower fourSiteModulus (num 32) fourSiteRelation S_tower X_to (num 32))
    (hright : Γ ⊢[PRAAx] modPRightInv Ψ₀ three fourSiteModulus (num 32) fourSiteRelation S_tower X_to z₀)
    (hleft : Γ ⊢[PRAAx] modPLeftInv Ψ₀ three fourSiteModulus (num 32) fourSiteRelation S_tower X_to z₀)
    (hzero : Γ ⊢[PRAAx] modPKernelPres Ψ₀ three (num 32) z₀)
    (hw : Γ ⊢[PRAAx] word four four j four) :
    let bwdData := padicLiftParam three fourSiteModulus (num 32) fourSiteRelation S_tower X_to z₀ (num 8)
    let X_alt := inst2 (padicLiftBody Ψ₀) (fourSiteUniformizer S_tower) bwdData
    let V_alt := inst2 (padicLiftBody Ψ₀) fourSiteUnitVec bwdData
    let Y_alt := jetMap (padicLiftBody Ψ₀) (wordLength four four) bwdData (fourSiteConcreteJet S_tower)
    Γ ⊢[PRAAx]
      integral three (multiply (natCode fourSiteModulus) (fourSiteTarget j)) ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R_alt S_alt X_alt V_alt Y_alt j l ≐
        entry (clearedScalar three four (num 32) R_alt S_alt (fourSiteTarget j)) l ⋏
      WordRead.normalizedRead three (num 8) four four (num 32) R_alt S_alt X_alt V_alt Y_alt j zero ≐
        select (fourSiteEdge j) zero c4374 := by
  intro bwdData X_alt V_alt Y_alt
  have hpkt := four_site_concrete_packet (Γ := Γ) S_tower zero zero zero zero
  let a := wordBlock (four : PTm n) four * four
  have hWd := cut_below_vanish fourSiteModulus (num 32) (wordLength four four)
    (wordTable four four fourSiteModulus (num 32) (fourSiteRawW S_tower)) a (Γ := Γ)
  have hA := cut_below_vanish fourSiteModulus (num 32) (wordLength four four)
    (wordTable four four fourSiteModulus (num 32) (fourSiteRawA S_tower)) a (Γ := Γ)
  have ha_block : Γ ⊢[PRAAx] le (wordBlock four four) a :=
    le_congr (Common.mul_one_right (wordBlock four four)) (.eqRefl a)
      (mul_le_mul_left (wordBlock four four) (Common.one_le_succ three))
  have ha_two : Γ ⊢[PRAAx] lt (wordIndex four four j four) (a * two) := by
    have hlt_len := word_index_lt four four j four hw (le_refl four)
    have h58 : Γ ⊢[PRAAx] le (succ (four : PTm n)) (four * two) := by
      have he5 : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ four := by apply deriveNat; ipra_simps; norm_num
      have he8 : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ four * two := by apply deriveNat; ipra_simps; norm_num
      exact le_congr he5 he8 (OrderTactics.num_le_num (a := 5) (b := 8) (by omega))
    exact lt_of_lt_of_le hlt_len
      (le_congr (.eqRefl _) (mul_assoc (wordBlock four four) four two).eqSymm
        (mul_le_mul_left (wordBlock four four) h58))
  have hent := four_site_raw_entries S_tower j hw
  have hspecs := four_site_wc_ac_specs j hw
  exact four_site_monic_iso_all35_original_packet_p3_H5 Ψ₀ R_alt S_alt fourSiteRelation S_tower
    X_to z₀ (fourSiteUniformizer S_tower) fourSiteUnitVec fourSiteUnitVec
    (fourSiteConcreteWd S_tower) (fourSiteConcreteExponent S_tower) a
    (fourSiteWc j) (fourSiteAc j) two j l
    hR_alt hpkt.andE₁ root_iso hright hleft hzero Common.one_le_two
    hpkt.andE₂.andE₁ hpkt.andE₂.andE₂ hw hWd hA ha_block ha_two
    hent.andE₁ hent.andE₂ hspecs.andE₁ hspecs.andE₂

end FourSiteConcreteNetwork

/-! ## Section 2: Rational `3`-adic Valuations Directly from the Modular Read -/

section FourSiteValuationReadout

/-- Exact `3`-adic valuation readout for all 35 degree-`4` four-site target coefficients,
derived directly from the modular residue `select (fourSiteEdge j) zero c4374` via
`ScalarResidueValuation`:
- on the 4 routed words `{8, 76, 140, 400}`, `nonzero (fourSiteTarget j)` and
  `value 3 (fourSiteTarget j) = -1` (`ZT.mk zero one`);
- on the 31 nonrouted words, `atLeast 3 0 (fourSiteTarget j)`;
- uniformly across all 35 words, `atLeast 3 (-fourSiteEdge j) (fourSiteTarget j)`. -/
theorem four_site_target_valuations (j : PTm n) (hw : Γ ⊢[PRAAx] word four four j four) :
    Γ ⊢[PRAAx]
      (fourSiteRouted j ⟶
        nonzero (fourSiteTarget j) ⋏
        ZT.eq (value three (fourSiteTarget j)) (ZT.mk zero one)) ⋏
      (neg (fourSiteRouted j) ⟶
        atLeast three (ZT.ofNat zero) (fourSiteTarget j)) ⋏
      atLeast three (ZT.mk zero (fourSiteEdge j)) (fourSiteTarget j) := by
  let q := pw (three : PTm n) (num 8)
  have hid := four_site_all35_error_and_target_identities j hw
  have hint : Γ ⊢[PRAAx] integral three (multiply (natCode q) (fourSiteTarget j)) :=
    hid.andE₂.andE₁
  have hed := four_site_edge_cases (Γ := Γ) j
  have hval_sep := four_site_routed_valuation_exact_p3_H5 (Γ := Γ) j
    (select (fourSiteEdge j) zero c4374) (.eqRefl _)
  have h7lt8 : Γ ⊢[PRAAx] lt (num 7 : PTm n) (num 8) := num_lt_of_lt 7 8 (by omega)
  have h8s : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ succ (num 7) := by apply deriveNat; ipra_simps; norm_num
  have hrouted : Γ ⊢[PRAAx] fourSiteRouted j ⟶
      nonzero (fourSiteTarget j) ⋏ ZT.eq (value three (fourSiteTarget j)) (ZT.mk zero one) := by
    refine .impI ?_
    let Δr : List (Fm PTm n) := fourSiteRouted j :: Γ
    have hr : Δr ⊢[PRAAx] fourSiteRouted j := Prf.hyp0
    have hsr : Δr ⊢[PRAAx]
        scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) ≐ c4374 :=
      hid.andE₂.andE₂.andE₁.wk.impE hr
    have hsep := hval_sep.andE₁.wk.impE hr
    let sr := scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j))
    have hd7 : Δr ⊢[PRAAx] dvd (pw three (num 7)) sr :=
      dvd_congr (hsep.andE₁.eqTrans hsr.eqSymm) hsep.andE₂.andE₁
    have hnd8 : Δr ⊢[PRAAx] neg (dvd (pw three (succ (num 7))) sr) := by
      refine .impI ?_
      let Δr2 : List (Fm PTm n) := dvd (pw three (succ (num 7))) sr :: Δr
      have hp8_eq : Δr2 ⊢[PRAAx] pw (three : PTm n) (succ (num 7)) ≐ pw three (num 8) :=
        congrAp2 powF h8s.wk.wk.eqSymm (.eqRefl three)
      have hd8 : Δr2 ⊢[PRAAx] dvd (pw three (num 8)) (select (fourSiteEdge j) zero c4374) :=
        dvd_congr (hsr.wk.eqTrans hsep.andE₁.wk.eqSymm)
          ((congrAp2 remF (.eqRefl sr) hp8_eq.eqSymm).eqTrans Prf.hyp0)
      exact hsep.andE₂.andE₂.andE₁.wk.impE hd8
    have hcv := cleared_value_of_scalar_residue three (num 8) (num 7) (fourSiteTarget j)
      prime_three h7lt8.wk hint.wk hd7 hnd8
    have h78_eq : Δr ⊢[PRAAx] ZT.eq (⟨num 7, num 8⟩ : ZT n) (ZT.mk zero one) := by
      apply ZT.derive
      change Groth.ι (Q.mk Δr (num 7)) - Groth.ι (Q.mk Δr (num 8)) =
        Groth.ι (Q.mk Δr zero) - Groth.ι (Q.mk Δr one)
      have e8 := natEq (h8s.wk : Δr ⊢[PRAAx] (num 8 : PTm n) ≐ succ (num 7))
      simp only [Q.mk_succ, Q.mk_zero, map_add, map_zero, map_one] at e8 ⊢
      linear_combination -e8
    exact .andI hcv.andE₁ (ZT.derive ((ZT.toZ_eq hcv.andE₂).trans (ZT.toZ_eq h78_eq)))
  have hnonrouted : Γ ⊢[PRAAx] neg (fourSiteRouted j) ⟶
      atLeast three (ZT.ofNat zero) (fourSiteTarget j) := by
    refine .impI ?_
    let Δn : List (Fm PTm n) := neg (fourSiteRouted j) :: Γ
    have hnr : Δn ⊢[PRAAx] neg (fourSiteRouted j) := Prf.hyp0
    have hsr0 : Δn ⊢[PRAAx]
        scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j)) ≐ zero :=
      (hid.andE₂.andE₂.andE₂.andE₁.wk.impE hnr).andE₂
    have hd8 : Δn ⊢[PRAAx]
        dvd (pw three (num 8)) (scalarResidue three (num 8) (multiply (natCode q) (fourSiteTarget j))) :=
      dvd_congr hsr0.eqSymm (rem_zero _)
    have hat8 := cleared_atLeast_of_scalar_residue three (num 8) (num 8) (fourSiteTarget j)
      prime_three (le_refl (num 8)) hint.wk hd8
    unfold atLeast at hat8 ⊢
    refine .impI ?_
    let Δn2 : List (Fm PTm n) := nonzero (fourSiteTarget j) :: Δn
    have hz : Δn2 ⊢[PRAAx] zle (⟨num 8, num 8⟩ : ZT n) (value three (fourSiteTarget j)) :=
      hat8.wk.impE Prf.hyp0
    change Δn2 ⊢[PRAAx] le (num 8 + (value three (fourSiteTarget j)).neg)
      ((value three (fourSiteTarget j)).pos + num 8) at hz
    change Δn2 ⊢[PRAAx] le (zero + (value three (fourSiteTarget j)).neg)
      ((value three (fourSiteTarget j)).pos + zero)
    ipra_le sl hz
  have huniform : Γ ⊢[PRAAx] atLeast three (ZT.mk zero (fourSiteEdge j)) (fourSiteTarget j) := by
    unfold atLeast
    refine .impI ?_
    let Δu : List (Fm PTm n) := nonzero (fourSiteTarget j) :: Γ
    have hrouted_u : Δu ⊢[PRAAx] _ := hrouted.wk
    have hnonrouted_u : Δu ⊢[PRAAx] _ := hnonrouted.wk
    have hed_u : Δu ⊢[PRAAx] _ := hed.wk
    ipra_cases (eq_or_ne (fourSiteEdge j) zero) as [he0, he_ne0]
      with [hrouted_u, hnonrouted_u, hed_u]
    · have hnr : ((fourSiteEdge j ≐ zero) :: Δu) ⊢[PRAAx] neg (fourSiteRouted j) := by
        refine .impI ?_
        have he1 := hed_u.andE₁.wk.impE Prf.hyp0
        exact succ_ne_zero (he1.eqSymm.eqTrans he0.wk)
      have hz0 := (hnonrouted_u.impE hnr).impE Prf.hyp1
      change _ ⊢[PRAAx] le (zero + (value three (fourSiteTarget j)).neg)
        ((value three (fourSiteTarget j)).pos + zero) at hz0
      change _ ⊢[PRAAx] le (zero + (value three (fourSiteTarget j)).neg)
        ((value three (fourSiteTarget j)).pos + fourSiteEdge j)
      exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) he0.eqSymm) hz0
    · have hrt : (neg (fourSiteEdge j ≐ zero) :: Δu) ⊢[PRAAx] fourSiteRouted j := by
        ipra_cases (eq_or_ne j (num 8)) as [h8, hne8] with [he_ne0, hed_u]
        · exact .orI₁ h8
        · ipra_cases (eq_or_ne j (num 76)) as [h76, hne76] with [he_ne0, hed_u, hne8]
          · exact .orI₂ (.orI₁ h76)
          · ipra_cases (eq_or_ne j c140) as [h140, hne140] with [he_ne0, hed_u, hne8, hne76]
            · exact .orI₂ (.orI₂ (.orI₁ h140))
            · ipra_cases (eq_or_ne j c400) as [h400, hne400] with [he_ne0, hed_u, hne8, hne76, hne140]
              · exact .orI₂ (.orI₂ (.orI₂ h400))
              · have hnr_all :
                    (neg (j ≐ c400) :: neg (j ≐ c140) :: neg (j ≐ num 76) ::
                      neg (j ≐ num 8) :: neg (fourSiteEdge j ≐ zero) :: Δu) ⊢[PRAAx]
                    neg (fourSiteRouted j) := by
                  refine .impI ?_
                  let Δall : List (Fm PTm n) :=
                    fourSiteRouted j :: neg (j ≐ c400) :: neg (j ≐ c140) :: neg (j ≐ num 76) ::
                      neg (j ≐ num 8) :: neg (fourSiteEdge j ≐ zero) :: Δu
                  have hr0 : Δall ⊢[PRAAx] j ≐ num 8 ⋎ (j ≐ num 76 ⋎ (j ≐ c140 ⋎ j ≐ c400)) := Prf.hyp0
                  have h1 : Δall ⊢[PRAAx] j ≐ num 76 ⋎ (j ≐ c140 ⋎ j ≐ c400) :=
                    Prf.orE hr0 (Prf.botE _ (hne8.wk.wk.impE Prf.hyp0)) Prf.hyp0
                  have h2 : Δall ⊢[PRAAx] j ≐ c140 ⋎ j ≐ c400 :=
                    Prf.orE h1 (Prf.botE _ (hne76.wk.wk.impE Prf.hyp0)) Prf.hyp0
                  have h3 : Δall ⊢[PRAAx] j ≐ c400 :=
                    Prf.orE h2 (Prf.botE _ (hne140.wk.wk.impE Prf.hyp0)) Prf.hyp0
                  exact hne400.wk.impE h3
                exact .botE _ (he_ne0.impE (hed_u.andE₂.impE hnr_all))
      have he1 := hed_u.andE₁.impE hrt
      have hrv := (hrouted_u.impE hrt).andE₂
      change _ ⊢[PRAAx] (value three (fourSiteTarget j)).pos + one ≐
        zero + (value three (fourSiteTarget j)).neg at hrv
      change _ ⊢[PRAAx] le (zero + (value three (fourSiteTarget j)).neg)
        ((value three (fourSiteTarget j)).pos + fourSiteEdge j)
      exact le_congr hrv (congrAdd (.eqRefl _) he1.eqSymm)
        (le_refl ((value three (fourSiteTarget j)).pos + one))
  exact .andI hrouted (.andI hnonrouted huniform)

end FourSiteValuationReadout

/-! ## Section 3: Selector Run and Exact Negative Cost Verification (`TowerReadFour`) -/

section FourSiteSelectorCost

/-- Unconditional inert-`3` exponential scales `(p, D, I, C) = (3, 8, 8, 4)` for the four-site tower. -/
theorem four_site_inert_scales :
    Γ ⊢[PRAAx] scales three (num 8) (num 8) four := by
  have hs := inert (Γ := Γ) three prime_three
  have hdeg : Γ ⊢[PRAAx] inertDegree (three : PTm n) ≐ num 8 := by
    have hsq := inert_square (Γ := Γ) three prime_three
    have h9 : Γ ⊢[PRAAx] (three : PTm n) * three ≐ succ (num 8) := by
      apply deriveNat; ipra_simps; norm_num
    exact succ_inj (hsq.eqTrans h9)
  have h31 : Γ ⊢[PRAAx] (three : PTm n) + one ≐ four := by
    apply deriveNat; ipra_simps; norm_num
  ipra_rw [hdeg, h31] at hs using [subst_scales]
  exact hs

/-- Run any routed four-site restriction (`fourSiteRouted j`, where `G(j) = -1/75` has valuation `-1`)
through `ShiftPrice.recover_price`, `ValuationFloor.selector_floor`,
`ValuationFloor.selector_strict_floor`, and `ValuationFloor.priced_product_floor` at
`(p, J, D, I, C, d) = (3, 0, 8, 8, 4, 4)` with `cost = 1, w = 2, fees = 0`:
- `shiftPrice 3 0 8 8 4 2 0 = 2`;
- `clearedEstimate` holds (`12 ≤ 8 · (-1 + 3) = 16`);
- unrounded `selectorTariff` holds at the negative price `ℓ = -2` (`8 · (-2 + 3) = 8 ≤ 12`),
  giving `selector_floor` `-2 ≤ value 3 (fourSiteTarget j)` and `priced_product_floor`
  `atLeast 3 (-2 + v_c) (c · fourSiteTarget j)`;
- strict discreteness tariff holds at `ℓ = -1` (`12 ≰ 8 · (-1 - 1 + 3) = 8`), giving the sharp
  `selector_strict_floor` `-1 ≤ value 3 (fourSiteTarget j)`. -/
theorem four_site_routed_selector_price (j : PTm n)
    (hw : Γ ⊢[PRAAx] word four four j four)
    (hr : Γ ⊢[PRAAx] fourSiteRouted j) :
    let y := fourSiteTarget j
    Γ ⊢[PRAAx]
      scales three (num 8) (num 8) four ⋏
      shiftPrice three zero (num 8) (num 8) four two zero ≐ two ⋏
      clearedEstimate three zero (num 8) (num 8) four four one two zero y ⋏
      selectorTariff three zero (num 8) (num 8) four four one two zero (ZT.mk zero two) ⋏
      zle (ZT.mk zero two) (value three y) ⋏
      zle (ZT.mk zero one) (value three y) := by
  intro y
  have hsc := four_site_inert_scales (Γ := Γ)
  have htv := (four_site_target_valuations j hw).andE₁.impE hr
  have hsp : Γ ⊢[PRAAx] shiftPrice three zero (num 8) (num 8) four two zero ≐ two := by
    unfold shiftPrice
    have hnum : Γ ⊢[PRAAx] pw (three : PTm n) zero * four + num 8 * zero ≐ four := by
      ipra_rw [pw_zero three]
      apply deriveNat; ipra_simps; norm_num
    have hden : Γ ⊢[PRAAx] pw (three : PTm n) zero * num 8 ≐ num 8 := by
      ipra_rw [pw_zero three]
      exact one_mul (num 8)
    have hquo0 : Γ ⊢[PRAAx] quo (four : PTm n) (num 8) ≐ zero :=
      (Division.div_mod_of_lt (Common.succ_pos (num 7))
        (lt_congr (by apply deriveNat; ipra_simps; norm_num : Γ ⊢[PRAAx] (num 4 : PTm n) ≐ four)
          (.eqRefl _) (num_lt_of_lt 4 8 (by omega)))).andE₁
    exact (congrAdd (congrAp2 quoF hnum hden) (.eqRefl two)).eqTrans
      ((congrAdd hquo0 (.eqRefl two)).eqTrans (zero_add two))
  have hv_eq : Γ ⊢[PRAAx]
      val three (zabs (numeratorOf y)) + one ≐ zero + val three (denominatorOf y) := htv.andE₂
  have hprice_ineq : Γ ⊢[PRAAx]
      le (four + monus three one * val three (denominatorOf y))
        (monus three one * (shiftPrice three zero (num 8) (num 8) four two zero +
          val three (zabs (numeratorOf y)) + one)) := by
    have hm3 : Γ ⊢[PRAAx] monus (three : PTm n) one ≐ two :=
      (monus_succ three zero).eqTrans ((congrPred (monus_zero three)).eqTrans (pred_succ two))
    have hv_den : Γ ⊢[PRAAx] val three (denominatorOf y) ≐ val three (zabs (numeratorOf y)) + one :=
      (zero_add _).eqSymm.eqTrans hv_eq.eqSymm
    have hlhs : Γ ⊢[PRAAx] four + monus three one * val three (denominatorOf y) ≐
        four + two * (val three (zabs (numeratorOf y)) + one) :=
      congrAdd (.eqRefl four) (congrMul hm3 hv_den)
    have hrhs : Γ ⊢[PRAAx]
        monus three one * (shiftPrice three zero (num 8) (num 8) four two zero +
          val three (zabs (numeratorOf y)) + one) ≐
        four + two * (val three (zabs (numeratorOf y)) + one) := by
      refine (congrMul hm3 (congrAdd (congrAdd hsp (.eqRefl _)) (.eqRefl one))).eqTrans ?_
      apply deriveNat
      simp only [four, two, one, Q.mk_succ, Q.mk_zero, Q.mk_add, Q.mk_mul,
        map_add, map_mul, map_zero, map_one]
      ring
    exact le_congr hlhs.eqSymm hrhs.eqSymm (le_refl _)
  have hest : Γ ⊢[PRAAx] clearedEstimate three zero (num 8) (num 8) four four one two zero y :=
    recover_price three zero (num 8) (num 8) four four one two zero zero y
      prime_three hsc (le_refl zero) hprice_ineq
  have hm4 : ∀ {Ξ : List (Fm PTm n)}, Ξ ⊢[PRAAx] monus (four : PTm n) one ≐ three :=
    fun {_} => (monus_succ four zero).eqTrans ((congrPred (monus_zero four)).eqTrans (pred_succ three))
  have htariff : Γ ⊢[PRAAx]
      selectorTariff three zero (num 8) (num 8) four four one two zero (ZT.mk zero two) := by
    unfold selectorTariff
    have h8_12 : Γ ⊢[PRAAx] zle (ZT.ofNat (num 8)) (ZT.ofNat (num 12)) := by
      unfold zle
      have hl : Γ ⊢[PRAAx] num 8 + zero ≐ (num 8 : PTm n) := add_zero (num 8)
      have hr_num : Γ ⊢[PRAAx] num 12 + zero ≐ (num 12 : PTm n) := add_zero (num 12)
      exact le_congr hl.eqSymm hr_num.eqSymm (OrderTactics.num_le_num (a := 8) (b := 12) (by omega))
    have eL : ZT.toZ Γ (ZT.ofNat (num 8)) =
        ZT.toZ Γ (ZT.ofNat (pw three zero * num 8) * (ZT.mk zero two + ZT.ofNat (two + one)) +
          ZT.ofNat (num 8 * zero)) := by
      have ep0 := natEq (pw_zero (Γ := Γ) three)
      rw [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat, ZT.toZ_ofNat,
        ZT.toZ_ofNat, ZT.toZ_ofNat]
      dsimp only [ZT.toZ]
      simp only [num, two, one, Q.mk_succ, Q.mk_zero, Q.mk_add, Q.mk_mul,
        map_add, map_mul, map_zero, map_one] at ep0 ⊢
      rw [ep0]; ring
    have eR : ZT.toZ Γ (ZT.ofNat (pw three zero * monus four one * four)) =
        ZT.toZ Γ (ZT.ofNat (num 12)) := by
      have ep0 := natEq (pw_zero (Γ := Γ) three)
      have em4 := natEq (hm4 (Ξ := Γ))
      simp only [ZT.toZ_ofNat, num, four, three, two, one,
        Q.mk_succ, Q.mk_zero, Q.mk_mul, map_add, map_mul, map_zero, map_one] at ep0 em4 ⊢
      rw [ep0, em4]; ring
    have hL_12 : Γ ⊢[PRAAx]
        zle (ZT.ofNat (pw three zero * num 8) * (ZT.mk zero two + ZT.ofNat (two + one)) +
          ZT.ofNat (num 8 * zero)) (ZT.ofNat (num 12)) := by
      have h1 := ZT.derive (Γ := Γ) eL
      ipra_zle zsl h8_12 with ZT.toZ_eq h1
    have h2 := ZT.derive (Γ := Γ) eR
    ipra_zle zsl hL_12 with ZT.toZ_eq h2
  have hfloor2 : Γ ⊢[PRAAx] zle (ZT.mk zero two) (value three y) :=
    selector_floor three zero (num 8) (num 8) four four one two zero y (ZT.mk zero two)
      prime_three hsc htariff hest
  have hstrict_tariff : Γ ⊢[PRAAx]
      neg (zle (ZT.ofNat (pw three zero * monus four one * four))
        (ZT.ofNat (pw three zero * num 8) * (ZT.mk zero one - ZT.ofNat one + ZT.ofNat (two + one)) +
          ZT.ofNat (num 8 * zero))) := by
    refine .impI ?_
    let φs : Fm PTm n := zle (ZT.ofNat (pw three zero * monus four one * four))
      (ZT.ofNat (pw three zero * num 8) * (ZT.mk zero one - ZT.ofNat one + ZT.ofNat (two + one)) +
        ZT.ofNat (num 8 * zero))
    let Δs : List (Fm PTm n) := φs :: Γ
    have hbad : Δs ⊢[PRAAx] φs := Prf.hyp0
    have eL : ZT.toZ Δs (ZT.ofNat (pw three zero * monus four one * four)) =
        ZT.toZ Δs (ZT.ofNat (num 12)) := by
      have ep0 := natEq (pw_zero (Γ := Δs) three)
      have em4 := natEq (hm4 (Ξ := Δs))
      simp only [ZT.toZ_ofNat, num, four, three, two, one,
        Q.mk_succ, Q.mk_zero, Q.mk_mul, map_add, map_mul, map_zero, map_one] at ep0 em4 ⊢
      rw [ep0, em4]; ring
    have eR : ZT.toZ Δs (ZT.ofNat (num 8)) =
        ZT.toZ Δs (ZT.ofNat (pw three zero * num 8) *
          (ZT.mk zero one - ZT.ofNat one + ZT.ofNat (two + one)) + ZT.ofNat (num 8 * zero)) := by
      have ep0 := natEq (pw_zero (Γ := Δs) three)
      rw [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat, ZT.toZ_ofNat,
        ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat]
      dsimp only [ZT.toZ]
      simp only [num, two, one, Q.mk_succ, Q.mk_zero, Q.mk_add, Q.mk_mul,
        map_add, map_mul, map_zero, map_one] at ep0 ⊢
      rw [ep0]; ring
    have h12_R : Δs ⊢[PRAAx] zle (ZT.ofNat (num 12))
        (ZT.ofNat (pw three zero * num 8) *
          (ZT.mk zero one - ZT.ofNat one + ZT.ofNat (two + one)) + ZT.ofNat (num 8 * zero)) := by
      have h1 := ZT.derive (Γ := Δs) eL
      ipra_zle zsl hbad with ZT.toZ_eq h1
    have h12_8 : Δs ⊢[PRAAx] zle (ZT.ofNat (num 12)) (ZT.ofNat (num 8)) := by
      have h2 := ZT.derive (Γ := Δs) eR
      ipra_zle zsl h12_R with ZT.toZ_eq h2
    change Δs ⊢[PRAAx] le (num 12 + zero) (num 8 + zero) at h12_8
    have h12_8' := le_congr (add_zero (num 12)) (add_zero (num 8)) h12_8
    exact lt_irrefl (num 8) _ (lt_of_lt_of_le (num_lt_of_lt 8 12 (by omega)) h12_8')
  have hfloor1 : Γ ⊢[PRAAx] zle (ZT.mk zero one) (value three y) :=
    selector_strict_floor three zero (num 8) (num 8) four four one two zero y (ZT.mk zero one)
      hstrict_tariff hest
  exact .andI hsc (.andI hsp (.andI hest (.andI htariff (.andI hfloor2 hfloor1))))

/-- Unconditional end-to-end four-site selector and product-floor certificate at word `(3, 1, 0, 0)`
(`j = 8`, packed address `2508`), with empty hypotheses. -/
theorem four_site_word_3100_selector_price (c : PTm n) :
    let y := fourSiteTarget (num 8)
    Γ ⊢[PRAAx]
      word four four (num 8) four ⋏
      wordIndex four four (num 8) four ≐ c2508 ⋏
      nonzero y ⋏
      ZT.eq (value three y) (ZT.mk zero one) ⋏
      clearedEstimate three zero (num 8) (num 8) four four one two zero y ⋏
      selectorTariff three zero (num 8) (num 8) four four one two zero (ZT.mk zero two) ⋏
      zle (ZT.mk zero one) (value three y) ⋏
      atLeast three (ZT.mk zero two + value three c) (multiply c y) := by
  intro y
  have haddr := four_site_word_3100_address (Γ := Γ)
  have hrt : Γ ⊢[PRAAx] fourSiteRouted (num 8) := .orI₁ (.eqRefl (num 8))
  have htv := (four_site_target_valuations (num 8) haddr.andE₁).andE₁.impE hrt
  have hsel := four_site_routed_selector_price (num 8) haddr.andE₁ hrt
  have hprod : Γ ⊢[PRAAx] atLeast three (ZT.mk zero two + value three c) (multiply c y) := by
    have hp := priced_product_floor (Γ := Γ) three zero (num 8) (num 8) four four one two zero c y
      (ZT.mk zero two + value three c)
    have htar_c : Γ ⊢[PRAAx]
        nonzero c ⟶ nonzero y ⟶
        selectorTariff three zero (num 8) (num 8) four four one two zero
          ((ZT.mk zero two + value three c) - value three c) := by
      refine .impI (.impI ?_)
      let Δc : List (Fm PTm n) := nonzero y :: nonzero c :: Γ
      have htar0 : Δc ⊢[PRAAx]
          selectorTariff three zero (num 8) (num 8) four four one two zero (ZT.mk zero two) :=
        hsel.andE₂.andE₂.andE₂.andE₁.wk.wk
      unfold selectorTariff at htar0 ⊢
      ipra_zle zsl htar0
    exact (((hp.impE prime_three).impE hsel.andE₁).impE (.impI hsel.andE₂.andE₂.andE₁.wk)).impE htar_c
  exact .andI haddr.andE₁ (.andI haddr.andE₂ (.andI htv.andE₁ (.andI htv.andE₂
    (.andI hsel.andE₂.andE₂.andE₁ (.andI hsel.andE₂.andE₂.andE₂.andE₁
      (.andI hsel.andE₂.andE₂.andE₂.andE₂.andE₂ hprod))))))

end FourSiteSelectorCost

end LeanProofs.IPRA.Algebra.FiniteSeries
