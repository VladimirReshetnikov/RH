import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonGrid

/-! For each occupied slot, any nonzero coefficient farther
to the right gives a sufficient estimate. In particular one
can use the leading term, with no denominator or valuation
to compute there. The factorial division is exact. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonSecant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HarmonicLogSum (fact_quo)
open PolynomialBisection (zle_scale_cancel)
open Primes (prime)
open Products (fact)
open RationalArgmin (rationalLE to_zle denominator_positive)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalPrimeValuation (nonzero value subst_value)
open RationalSupMetric (denominatorOf)
open TerminalNewtonPath (walk supporting)
open TerminalNewtonSelect (secant)
open private one_value from IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compare (X Y : ZT n) (a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] rationalLE (normalize X a) (normalize Y b)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat b*X) (ZT.ofNat a*Y) := by
  have dx := ZT.toZ_eq (normalize_preserves_value X a ha)
  have dy := ZT.toZ_eq (normalize_preserves_value Y b hb)
  have c := to_zle _ _ h
  apply zle_scale_cancel (Common.one_le_mul _ _
    (denominator_positive (normalize X a)) (denominator_positive (normalize Y b)))
  ipra_zle 𝔞 a*𝔞 b*zsl c with
    𝔞 a*𝔞 (denominatorOf (normalize X a))*dy - 𝔞 b*𝔞 (denominatorOf (normalize Y b))*dx

private theorem paid (a b L : PTm n) (X Y Z K E : ZT n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hL : Γ ⊢[PRAAx] le a L)
    (h : Γ ⊢[PRAAx] rationalLE (normalize (Y-X) a) (normalize (Z-X) b))
    (test : Γ ⊢[PRAAx] zle (ZT.ofNat b*(K-E)) (ZT.ofNat (fact L)*(X-Z))) :
    Γ ⊢[PRAAx] zle K (ZT.ofNat (quo (fact L) a)*(X-Y)+E) := by
  have scale : Γ ⊢[PRAAx] fact L ≐ a*quo (fact L) a := by
    have hs := (monus_zero a).eqSymm.eqTrans (Common.monus_succ_of_lt ha)
    have e := fact_quo (le_congr hs (.eqRefl _) hL)
    ipra_rw [← hs] at e
    exact e
  have bound := compare _ _ _ _ ha hb h
  apply zle_scale_cancel hb
  ipra_zle zsl test + 𝔞 (quo (fact L) a)*zsl bound with
    (ZT.toZ Γ Z - ZT.toZ Γ X)*natEq scale

def amount (P p L j k : PTm n) :=
  ZT.ofNat (quo (fact L) (monus k j))*(value p (entry P j)-value p (entry P k))

theorem at_coefficient (P p m L i h : PTm n) (K E : ZT n)
    (hw : Γ ⊢[PRAAx] le one (monus (walk P p m (succ i)) (walk P p m i)))
    (hL : Γ ⊢[PRAAx] le (walk P p m (succ i)) L)
    (hj : Γ ⊢[PRAAx] lt (walk P p m i) h) (hh : Γ ⊢[PRAAx] le h m)
    (hn : Γ ⊢[PRAAx] nonzero (entry P h))
    (test : Γ ⊢[PRAAx] zle (ZT.ofNat (monus h (walk P p m i))*(K-E))
      (ZT.ofNat (fact L)*(value p (entry P (walk P p m i))-value p (entry P h)))) :
    Γ ⊢[PRAAx] zle K (amount P p L (walk P p m i) (walk P p m (succ i))+E) :=
  paid _ _ _ _ _ _ _ _ hw (Common.one_le_monus_of_lt _ _ hj)
    (le_trans (Common.monus_le_self _ _) hL) (supporting P p m i h hh hj hn) test

theorem occupied {j k m : PTm n} (hw : Γ ⊢[PRAAx] le one (monus k j))
    (hk : Γ ⊢[PRAAx] le k m) : Γ ⊢[PRAAx] lt j m := by
  ipra_cases (lt_or_le j k) as [h,h] with [hw,hk]
  · exact le_trans h hk
  · exact lt_irrefl zero _ (le_congr (.eqRefl _) h hw)

theorem at_leading (P p m L i : PTm n) (K E : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] entry P m ≐ scalarOne)
    (hw : Γ ⊢[PRAAx] le one (monus (walk P p m (succ i)) (walk P p m i)))
    (hk : Γ ⊢[PRAAx] le (walk P p m (succ i)) m)
    (hL : Γ ⊢[PRAAx] le m L)
    (test : Γ ⊢[PRAAx] zle (ZT.ofNat (monus m (walk P p m i))*(K-E))
      (ZT.ofNat (fact L)*value p (entry P (walk P p m i)))) :
    Γ ⊢[PRAAx] zle K (amount P p L (walk P p m i) (walk P p m (succ i))+E) := by
  have h := one_value p hp
  ipra_rw [← hm] at h using [RationalPrimeValuation.subst_nonzero,ZT.subst_eq,subst_value]
  apply at_coefficient P p m L i m K E hw (le_trans hk hL) (occupied hw hk) (le_refl _) h.andE₁
  have hz : Γ ⊢[PRAAx] ZT.eq (value p (entry P m)) (ZT.ofNat zero) := h.andE₂
  ipra_zle zsl test with -𝔞 (fact L)*ZT.toZ_eq hz

#print axioms at_coefficient
#print axioms at_leading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonSecant
