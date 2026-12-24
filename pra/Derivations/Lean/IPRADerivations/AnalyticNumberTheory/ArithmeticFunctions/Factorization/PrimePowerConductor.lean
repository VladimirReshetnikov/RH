import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.DescendingPrimeChain

/-! # Conductors with a binary factor and a descending chain of odd primes

Multiplication by a prime power either extends the exponent of two
or inserts a factor into the odd chain, merging equal primes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

def Conductor (D : PRAModel) (x : D.V) (M : PTm 1) : Prop :=
  ∃ a N t, Chain D x N t ∧ lt two t ∈ theory D x ∧
    (pw two (succ (succ a)) * N ≐ M) ∈ theory D x

variable {D : PRAModel} {x : D.V} {M N p : PTm 1}

theorem Chain.positive {t : PTm 1} (chain : Chain D x M t) : le one M ∈ theory D x := by
  induction chain with
  | start =>
    ipra_derive []
    exact le_refl one
  | adjoin _ e hp _ _ ih =>
    ipra_derive [hp,ih]
    exact Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ e)) ih

theorem Conductor.two_le (base : Conductor D x M) : le two M ∈ theory D x := by
  obtain ⟨a,N,t,c,_,eq⟩ := base
  ipra_derive [eq,pos := c.positive]
  refine le_congr (Common.mul_one_right two) eq (Common.mul_le_mul ?_ pos)
  exact le_congr (one_mul two) (pw_succ two (succ a)).eqSymm
    (Common.mul_le_mul (pw_one_le Common.one_le_two (succ a)) (le_refl two))

theorem Conductor.binary (a : PTm 1) : Conductor D x (pw two (succ (succ a))) := by
  refine ⟨a,one,succ two,.start _,?_,?_⟩
  · ipra_derive []
    exact le_refl _
  · ipra_derive []
    exact Common.mul_one_right _

theorem Conductor.congr (base : Conductor D x M) (eq : (M ≐ N) ∈ theory D x) :
    Conductor D x N := by
  obtain ⟨a,L,t,chain,lo,source⟩ := base
  exact ⟨a,L,t,chain,lo,ipra_fact [source,eq] => source.eqTrans eq⟩

theorem Conductor.mul_power (base : Conductor D x M) (e : PTm 1) (hp : prime p ∈ theory D x) :
    Conductor D x (M * pw p e) := by
  have zero_cases : ((e ≐ zero) ⋎ (e ≐ succ (pred e))) ∈ theory D x := by
    ipra_derive []
    exact zero_or_succ e
  rcases mem_or_iff.mp zero_cases with z | pos
  · refine base.congr ?_
    ipra_derive [z]
    exact (Common.mul_one_right M).eqSymm.eqTrans
      (congrMul (.eqRefl M) (((congrAp2 powF z (.eqRefl p)).eqTrans (pw_zero p)).eqSymm))
  obtain ⟨a,L,t,chain,lo,source⟩ := base
  rcases mem_or_iff.mp (ipra_fact [hp] => lt_or_eq_of_le hp.andE₁) with odd | binary
  · obtain ⟨K,u,tail,low,eq⟩ := chain.insert (pred e) hp odd lo odd
    refine ⟨a,K,u,tail,low,?_⟩
    ipra_derive [pos,source,eq]
    have step := (congrMul (congrAp2 powF pos (.eqRefl p)) (.eqRefl L)).eqTrans eq
    ipra_lc 𝔞 (pw p e) * natEq source - 𝔞 (pw two (succ (succ a))) * natEq step
  · refine ⟨a+e,L,t,chain,lo,?_⟩
    ipra_derive [binary,source]
    have factor := congrAp2 powF (.eqRefl e) binary
    have merge := (pw_add two (succ (succ a)) e).eqTrans
      (congrMul (.eqRefl _) factor)
    refine (congrMul (Prf.eqTrans (congrAp2 powF ?_ (.eqRefl two)) merge) (.eqRefl L)).eqTrans ?_
    · ipra_ring
    · ipra_lc 𝔞 (pw p e) * natEq source

theorem Conductor.mul_prime (base : Conductor D x M) (hp : prime p ∈ theory D x) :
    Conductor D x (M * p) := by
  refine (base.mul_power one hp).congr ?_
  ipra_derive []
  exact congrMul (.eqRefl M) (pw_one p)

#print axioms Chain.positive
#print axioms Conductor.two_le
#print axioms Conductor.binary
#print axioms Conductor.congr
#print axioms Conductor.mul_power
#print axioms Conductor.mul_prime

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
