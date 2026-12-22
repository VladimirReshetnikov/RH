import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSecantBounds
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
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_quotient)
open Primes (prime)
open Products (fact)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (one_value nonzero value subst_value)
open TerminalNewtonPath (walk supporting)
open TerminalNewtonSelect (secant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalNormalizedOrder (compare)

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
  RationalSecantBounds.lower_of_secant hw (Common.one_le_monus_of_lt _ _ hj)
    (factorial_quotient _ _ hw (le_trans (Common.monus_le_self _ _) hL)).eqSymm
    (supporting P p m i h hh hj hn) test

theorem occupied {j k m : PTm n} (hw : Γ ⊢[PRAAx] le one (monus k j))
    (hk : Γ ⊢[PRAAx] le k m) : Γ ⊢[PRAAx] lt j m :=
  le_trans (LeanProofs.IPRA.Foundations.IntervalPacking.lt_of_monus_pos hw) hk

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
