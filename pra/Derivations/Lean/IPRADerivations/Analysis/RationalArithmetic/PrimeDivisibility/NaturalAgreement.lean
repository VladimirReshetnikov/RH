import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianAgreementEmbedding
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegerAgreement
import IPRADerivations.Foundations.ChineseRemainder

/-! # Natural representatives of prime-power agreement

Two natural numbers agree as rational codes exactly when they
have the same remainder. The same test applies on the real axis. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply natCode_represents)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalSupMetric (numeratorOf)
open RationalGaussianEmbedding (embed)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_agreement {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k a b) : Γ ⊢[PRAAx] agreesAt p k b a :=
  agrees_of_q_embed (q_agree_symm hp (q_agree_embed hp h))

theorem nat_integral (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (natCode a) := by
  refine .impI ?_
  exact .botE _ ((ValuationMul.not_dvd_one hp.andE₁.wk).impE
    (dvd_congr (RationalIntegerNormalization.normalize_unit_denominator _) Prf.hyp0))

theorem multiply_natural {p k t y : PTm n} (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k t (natCode y)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply t (natCode a)) (natCode (y*a)) :=
  agree_congr (multiply_commutative _ _) ((multiply_commutative _ _).eqTrans
    (natCode_multiply _ _)) (agree_integral_factor hp (nat_integral p a hp) h)

theorem natural_agreement {p k x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] rem x (pw p k) ≐ rem y (pw p k)) :
    Γ ⊢[PRAAx] agreesAt p k (natCode x) (natCode y) :=
  agree_chain hp (reverse_agreement hp (agree_remainder _ _ _ hp))
    (agree_congr (natCode_congr e.eqSymm) (.eqRefl _) (agree_remainder _ _ _ hp))

theorem natural_size (a : PTm n) :
    Γ ⊢[PRAAx] zabs (numeratorOf (natCode a)) ≐ a := by
  have r := ZT.toZ_eq (natCode_represents (Γ := Γ) a)
  have e := natEq (normalize_unit_denominator (Γ := Γ) (ZT.ofNat a))
  refine (zabs_congr ?_).eqTrans (zabs_ofNat a)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,natCode,e,Q.mk_one,map_one,_root_.mul_one] at r ⊢
  exact r.symm

theorem difference (a b : PTm n) (h : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] RationalArithmetic.add (natCode a) (RationalArithmetic.negative (natCode b))
      ≐ natCode (monus a b) := by
  have r := RationalRepresentations.represents_add _ _ _ _ _ _
    (natCode_represents (Γ := Γ) a)
    (RationalRepresentations.represents_negative _ _ _ (natCode_represents b))
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one)) r (natCode_represents (monus a b))
    (RationalAlgebra.positive_product (le_refl one) (le_refl one)) (le_refl one)
  ipra_lc natEq (eq_add_of_le h)

theorem ordered {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] le b a)
    (e : Γ ⊢[PRAAx] agreesAt p k (natCode a) (natCode b)) :
    Γ ⊢[PRAAx] rem a (pw p k) ≐ rem b (pw p k) := by
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  have v := sDivisible_congr p k (difference _ _ h) e
  have d := eq_of_dvd' pos (dvd_congr (natural_size _) v.andE₂)
  refine rem_eq_of_eq pos (k₁ := zero) (k₂ := quo (monus a b) (pw p k)) ?_
  ipra_lc natEq (eq_add_of_le h) + natEq d

theorem residues {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] qAgrees p k (embed (natCode a)) (embed (natCode b))) :
    Γ ⊢[PRAAx] rem a (pw p k) ≐ rem b (pw p k) := by
  have h := agrees_of_q_embed e
  ipra_cases (le_total b a) as [ba,ab] with [hp,h]
  · exact ordered hp ba h
  · exact (ordered hp ab (reverse_agreement hp h)).eqSymm

#print axioms natural_size
#print axioms difference
#print axioms ordered
#print axioms residues

#print axioms reverse_agreement
#print axioms nat_integral
#print axioms multiply_natural
#print axioms natural_agreement

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
