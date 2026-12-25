import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ObservedRadicalBounds
import IPRADerivations.Core.OffsetOrder

/-! # Multiplication tests from the two cases of the power table

A product is supported on one block. Its position and coefficients
depend on whether the sum of the radical exponents reaches the degree. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues (label)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power)
open RationalFirstBlock (block subst_block)
open RationalFunctionalPairing (sampleProduct)
open RationalKroneckerProduct (kron_quo_lt)
open RationalMatrixAlgebra (matMul matEq subst_matMul subst_matEq)
open RationalPowerColumn (ascending subst_ascending)
open RationalStarAlgebraTraceForm (stdCol algMul subst_stdCol subst_algMul)

variable {n : ℕ}

def intoBlock (N P d s G : PTm n) :=
  matMul (block N (phi P) s) (ascending G (phi P)) d (phi P) one

def tableEntry (N P A E d i k : PTm n) : Fm PTm n :=
  let h := phi P
  let t := quo i h + quo k h
  let b := rem i h
  let c := rem k h
  let out := algMul E d (stdCol d i) (stdCol d k)
  (lt t N ⟶ matEq out (intoBlock N P d t (reduced P b c)) d one) ⋏
    (le N t ⟶ matEq out (intoBlock N P d (monus t N) (wrapped P A b c)) d one)

ipra_subst intoBlock [subst_matMul,subst_block,subst_ascending,phi]
ipra_subst tableEntry [subst_matEq,subst_algMul,subst_stdCol,subst_intoBlock,
  subst_reduced,subst_wrapped,phi,quo,rem,PTm.subst_monus]

variable {Γ : List (Fm PTm 1)} {N P A E d p j i k s Q : PTm 1}

theorem program_readout (A p Q j G : PTm 1) (hs : Γ ⊢[PRAAx] lt s N)
    (dim : Γ ⊢[PRAAx] d ≐ N*phi P) (hh : Γ ⊢[PRAAx] le one (phi P))
    (entry : Γ ⊢[PRAAx] matEq (algMul E d (stdCol d i) (stdCol d k))
      (intoBlock N P d s G) d one) :
    Γ ⊢[PRAAx] sampleProduct (program N P A p Q) E d j i k ≐ readout N P A p j Q s G :=
  product_observation (program N P A p Q) E G j i k (power (root N P A p j Q) s) p P (label P j)
    hs dim hh (program_scaled N P A p Q j s) entry

theorem program_product (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (dim : Γ ⊢[PRAAx] d ≐ N*phi P) (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le (productClock P A Q) p)
    (tab : Γ ⊢[PRAAx] tableEntry N P A E d i k) :
    Γ ⊢[PRAAx] distanceBounded (sampleProduct (program N P A p Q) E d j i k)
      (qmul (inst3 (program N P A p Q) i j (var 0)) (inst3 (program N P A p Q) k j (var 0)))
      (errorCap N P A) Q := by
  rw [program_at,program_at]
  have hh := le_trans (Common.one_le_succ j) hj
  have hb := (div_mod_at (x := i) (Common.pos_of_one_le hh)).andE₂
  have hc := (div_mod_at (x := k) (Common.pos_of_one_le hh)).andE₂
  have hu := kron_quo_lt (lt_congr (.eqRefl i) dim hi)
  have hv := kron_quo_lt (lt_congr (.eqRefl k) dim hk)
  let t := quo i (phi P) + quo k (phi P)
  ipra_rcases lt_or_le t N as below | above with [hP,hj,dim,hQ,hp,tab,hh,hb,hc,hu,hv]
  · have read := program_readout A p Q j _ below dim hh (tab.andE₁.impE below)
    exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (reduced_product hP hj hb hc below hQ hp)
  · have e := (eq_add_of_le above).eqTrans (add_comm _ _)
    have bound := lt_of_lt_of_le (Order.add_lt_add_left _ hv) (add_le_add_right N (le_of_lt hu))
    have hs := Order.monus_lt_of_le_of_lt_add above bound
    have read := program_readout A p Q j _ hs dim hh (tab.andE₂.impE above)
    exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (wrapped_product hP hj hb hc e hs hQ hp)

#print axioms subst_intoBlock
#print axioms subst_tableEntry
#print axioms program_readout
#print axioms program_product

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
