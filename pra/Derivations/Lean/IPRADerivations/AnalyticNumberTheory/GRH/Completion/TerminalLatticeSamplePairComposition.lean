import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPolynomial

/-! Evaluate a rational polynomial after a polynomial substitution.
Each Horner step multiplies rational coefficient lists and adds a
padded constant. The width of the intermediate list depends only
on the declared degree and the step number. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (horner hornerF horner_succ horner_zero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup subst_coefficients)
open RationalPolynomialBuffersGaussianEmbedding (zeros added subst_zeros subst_added)
open RationalPolynomialProductGaussianEmbedding (product subst_product)
open TerminalGeneratorReadback (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def step (P C d t A : PTm n) :=
  let w := succ (d*t + d)
  added (product A C (d*t) d) (constantRow (entry P t) w) w

private def start : PTm 1 := zeros one
private def next : PTm 3 :=
  step (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def compose (P C d t : PTm n) := ap2 (rec2 start next) t (pairT P (pairT C d))

ipra_subst step [subst_added,subst_product,subst_constantRow,subst_entry]
ipra_subst compose

theorem compose_zero (P C d : PTm n) : Γ ⊢[PRAAx] compose P C d zero ≐ zeros one := by
  refine (rec2_zero start next _).eqTrans ?_
  ipra_eval [start,subst_zeros]

theorem compose_succ (P C d t : PTm n) : Γ ⊢[PRAAx]
    compose P C d (succ t) ≐ step P C d t (compose P C d t) := by
  refine (rec2_succ start next _ _).eqTrans ?_
  ipra_eval [next,subst_step,compose]

def reads (P C d m t z : PTm n) :=
  value (compose P C d t) (succ (d*t)) z ≐
    horner (RationalPolynomialGaussianEmbedding.coefficients P m) (value C (succ d) z) t

ipra_subst reads [subst_value,RationalPolynomialGaussianEmbedding.subst_coefficients,subst_compose,GaussianRationalHorner.subst_horner]

theorem initial (P C d m z : PTm n) : Γ ⊢[PRAAx] reads P C d m zero z := by
  unfold reads
  ipra_rw [mul_zero d, compose_zero P C d] using [subst_value]
  exact (TerminalCrossPolynomial.empty zero z).eqTrans (horner_zero _ _).eqSymm

theorem advance (P C d m t z : PTm n) (ht : Γ ⊢[PRAAx] lt t m)
    (h : Γ ⊢[PRAAx] reads P C d m t z) : Γ ⊢[PRAAx] reads P C d m (succ t) z := by
  unfold reads
  ipra_rw [mul_succ d t, compose_succ P C d t] using [subst_value]
  refine (TerminalCrossPolynomial.add _ _ _ _).eqTrans (Prf.eqTrans ?_ (horner_succ _ _ _).eqSymm)
  exact qadd_congr ((TerminalCrossPolynomial.mul _ _ _ _ _).eqTrans (qmul_congr h (.eqRefl _)))
    ((constant_value _ _ _ (Common.one_le_succ _)).eqTrans (coefficient_lookup P m t ht).eqSymm)

theorem substitution (P C d m z : PTm n) : Γ ⊢[PRAAx]
    value (compose P C d m) (succ (d*m)) z ≐ value P m (value C (succ d) z) := by
  have all (t : PTm n) (ht : Γ ⊢[PRAAx] le t m) : Γ ⊢[PRAAx] reads P C d m t z := by
    ipra_induct_upto t using [subst_reads]
    · exact initial _ _ _ _ _
    · ipra_step [ih,hj] with [ht] using [subst_reads]
      exact advance _ _ _ _ _ _ (le_trans hj ht) ih
  exact (all m (le_refl _)).eqTrans
    (congrAp3 hornerF (coefficients_length P m).eqSymm (.eqRefl _) (.eqRefl _))

#print axioms compose_zero
#print axioms compose_succ
#print axioms initial
#print axioms advance
#print axioms substitution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
