import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Inserting a prime power into a descending factorization

The list of factors is finite in the metatheory. Primes, exponents and
comparisons are interpreted at a point of the arithmetic model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

/-- The second index bounds the next prime that can be adjoined. -/
inductive Chain (D : PRAModel) (x : D.V) : PTm 1 → PTm 1 → Prop where
  | start (limit : PTm 1) : Chain D x one limit
  | adjoin {M limit p : PTm 1} (base : Chain D x M limit) (e : PTm 1)
      (hp : prime p ∈ theory D x) (small : lt p limit ∈ theory D x)
      (odd : lt two p ∈ theory D x) : Chain D x (pw p (succ e) * M) p

variable {D : PRAModel} {x : D.V} {M limit p b : PTm 1}

/-- Insert in descending order, adding exponents if the prime is already present. -/
theorem Chain.insert (base : Chain D x M limit) (e : PTm 1)
    (hp : prime p ∈ theory D x) (odd : lt two p ∈ theory D x)
    (lo : lt b limit ∈ theory D x) (bp : lt b p ∈ theory D x) :
    ∃ N t, Chain D x N t ∧ lt b t ∈ theory D x ∧ (pw p (succ e) * M ≐ N) ∈ theory D x := by
  induction base generalizing b with
  | start limit =>
    have above_self : lt p (succ p) ∈ theory D x := by ipra_derive []; exact le_refl _
    refine ⟨_,_,Chain.adjoin (.start (succ p)) e hp above_self odd,bp,?_⟩
    ipra_derive []
    exact .eqRefl _
  | @adjoin M limit r base a hr small rodd ih =>
    have cmp : (lt p r ⋎ le r p) ∈ theory D x := by ipra_derive []; exact lt_or_le _ _
    rcases mem_or_iff.mp cmp with below | ge
    · refine ⟨_,_,(base.adjoin a hr small rodd).adjoin e hp below odd,bp,?_⟩
      ipra_derive []
      exact .eqRefl _
    rcases mem_or_iff.mp (ipra_fact [ge] => lt_or_eq_of_le ge) with above | same
    · obtain ⟨N,t,chain,rt,eq⟩ := ih (b := r) small above
      refine ⟨_,_,chain.adjoin a hr rt rodd,lo,?_⟩
      ipra_derive [eq]
      ipra_lc 𝔞 (pw r (succ a)) * natEq eq
    · refine ⟨_,_,base.adjoin (e + succ a) hr small rodd,lo,?_⟩
      ipra_derive [same]
      refine (congrMul (congrAp2 powF (.eqRefl (succ e)) same.eqSymm) (.eqRefl _)).eqTrans ?_
      refine (mul_assoc _ _ _).eqSymm.eqTrans (congrMul ?_ (.eqRefl _))
      exact (pw_add r (succ e) (succ a)).eqSymm.eqTrans
        (congrAp2 powF (succ_add e (succ a)) (.eqRefl r))

#print axioms Chain.insert

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
