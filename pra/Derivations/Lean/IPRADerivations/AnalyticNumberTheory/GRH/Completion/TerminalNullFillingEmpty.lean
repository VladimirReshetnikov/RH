import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotVector

/-! The sparse vector of the empty filling is the actual searched unit
of the lifted residue packet, including at arbitrary positive spacing. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient
  exponent_inside exponent_outside)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalSyntheticDivision (qone qone_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open SourceCoefficientReductionSignedScalar (signed_one)
open SourceCoefficientReductionIntegerReading (integer_parts_of_reading)
open TerminalFillingPolynomialProduct (fillingPolynomial
  fillingHorizon empty_filling_horizon)
open private fold_zero from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_lift_one (q : PTm n) : Γ ⊢[PRAAx] integerLift q qone ≐ one := by
  have read := (recode_eq (Γ := Γ) _ qone_canonical).eqTrans signed_one.eqSymm
  have h := integer_parts_of_reading _ _ _ read
  have a := h.andE₁.eqTrans (monus_zero _)
  have b := h.andE₂.eqTrans (zero_monus _)
  exact (congrAdd a (mul_eq_zero_of_right (a := monus q one) b)).eqTrans (add_zero _)

private theorem quotient_live (l W : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (nz : Γ ⊢[PRAAx] neg (l ≐ zero)) (hit : Γ ⊢[PRAAx] rem l W ≐ zero) :
    Γ ⊢[PRAAx] lt zero (quo l W) := by
  have eq := (div_mod_at (x := l) (Common.pos_of_one_le hw)).andE₁.eqTrans
    ((congrAdd (.eqRefl _) hit).eqTrans (add_zero _))
  refine Order.lt_of_le_of_ne (zero_le _) (.impI (nz.wk.impE ?_))
  exact eq.wk.eqTrans (mul_eq_zero_of_right Prf.hyp0.eqSymm)

private theorem lift_value (q : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] integerLift q x ≐ integerLift q y := by
  ipra_congr (integerLift (var 0) (var 1) : PTm 2) with [.eqRefl q,e]

private theorem singleton_lift (q k C : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hc : Γ ⊢[PRAAx] integerLift q (entry C zero) ≐ one) :
    Γ ⊢[PRAAx] rem (integerLift q (exponentCoefficient C zero k)) q ≐ eqb k zero := by
  refine .orE (lt_or_le zero k) ?_ ?_
  · have large : (lt zero k) :: Γ ⊢[PRAAx] lt zero k := Prf.hyp0
    have z := (lift_value q (exponent_outside C zero k large)).eqTrans (integer_lift_zero q)
    exact (congrAp2 remF z (.eqRefl q)).eqTrans ((rem_zero q).eqTrans (eqb_zero_of_gt large).eqSymm)
  · have small : (le k zero) :: Γ ⊢[PRAAx] le k zero := Prf.hyp0
    have e := (exponent_inside C zero k small).eqTrans
      (entry_congr (.eqRefl C) (zero_monus k))
    have z := le_antisymm small (zero_le k)
    refine (congrAp2 remF ((lift_value q e).eqTrans hc.wk) (.eqRefl q)).eqTrans ?_
    have qr := (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hq)) hq).andE₂
    exact qr.wk.eqTrans (eqb_of_eq z).eqSymm

private theorem zero_digit (l W : PTm n) (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] eqb (rem l W) zero * eqb (quo l W) zero ≐ eqb l zero := by
  refine .orE (eq_or_ne l zero) ?_ ?_
  · have z : (l ≐ zero) :: Γ ⊢[PRAAx] l ≐ zero := Prf.hyp0
    have low := Division.div_mod_of_lt (Common.pos_of_one_le hw.wk)
      (lt_congr z.eqSymm (.eqRefl W) hw.wk)
    exact (congrMul (eqb_of_eq (low.andE₂.eqTrans z)) (eqb_of_eq low.andE₁)).eqTrans
      ((one_mul one).eqTrans (eqb_of_eq z).eqSymm)
  · have nz : neg (l ≐ zero) :: Γ ⊢[PRAAx] neg (l ≐ zero) := Prf.hyp0
    refine .eqTrans ?_ (eqb_of_ne nz).eqSymm
    refine .orE (eq_or_ne (rem l W) zero) ?_ ?_
    · exact mul_eq_zero_of_right (eqb_zero_of_gt (quotient_live l W hw.wk.wk nz.wk Prf.hyp0))
    · exact mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)

theorem spaced_one (q W C l : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hw : Γ ⊢[PRAAx] le one W) (hc : Γ ⊢[PRAAx] integerLift q (entry C zero) ≐ one) :
    Γ ⊢[PRAAx] spacedCoefficient q W C zero l ≐ eqb l zero :=
  (congrMul (.eqRefl (eqb (rem l W) zero)) (singleton_lift q (quo l W) C hq hc)).eqTrans
    (zero_digit l W hw)

private theorem vector_singleton (q F W C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hw : Γ ⊢[PRAAx] le one W) (hc : Γ ⊢[PRAAx] integerLift q (entry C zero) ≐ one) :
    Γ ⊢[PRAAx] polynomialVector q F W C zero ≐ coordinateVector F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hw,hc] using [subst_coordinateVector,subst_polynomialVector,subst_entry,subst_integerLift]
  exact (polynomial_vector_at _ _ _ _ _ _ hl).eqTrans
    ((spaced_one _ _ _ _ hq hw hc).eqTrans (coordinate_vector_at _ _ _ hl).eqSymm)

theorem polynomial_vector_one (q F W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] polynomialVector q F W (GaussianRationalMonicReduction.singleton qone) zero ≐ coordinateVector F zero :=
  vector_singleton q F W (GaussianRationalMonicReduction.singleton qone) hq hw
    ((lift_value q (singleton_lookup qone)).eqTrans (integer_lift_one q))

theorem empty_filling_vector (p F S H W A b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] unit (liftPacket p F S H) ≐ polynomialVector (pw p (succ H)) F W
      (fillingPolynomial A b zero) (fillingHorizon A b zero) := by
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  refine (lift_unit_monomial p F S H hp hF).eqTrans ((polynomial_vector_one _ F W hq hw).eqSymm.eqTrans ?_)
  ipra_congr (polynomialVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl (pw p (succ H)),.eqRefl F,.eqRefl W,(fold_zero A b).eqSymm,
      (empty_filling_horizon A b).eqSymm]

#print axioms integer_lift_one
#print axioms spaced_one
#print axioms polynomial_vector_one
#print axioms empty_filling_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
