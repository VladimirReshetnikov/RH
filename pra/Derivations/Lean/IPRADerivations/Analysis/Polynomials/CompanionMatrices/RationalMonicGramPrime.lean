import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicGram
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicIndexBound

/-! A local price can be tested on the ordinary power basis, or on
a higher power with a chosen number of extra p-adic digits. Both use
the same determinant and yield the same signed inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPrime

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open Primes (prime)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value)
open RationalScalarRows (rows ready)
open RationalGramDenominators (total positive)
open RationalMonicGram (element exception at_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rational (F m P Q h k d : PTm n) := norm (rows F m) (element F m P Q h k d) m

def probe (p F m P Q h k d S v : PTm n) (e : ZT n) :=
  exception p F m P Q h k d e ⟶
    (RationalMonicBasisTest.test p F (element F m P Q h k d) m S e ⋎
     RationalMonicIndexBound.test p F (element F m P Q h k d) m S v e)

ipra_subst rational [RationalMonicScalarNorm.subst_norm,RationalScalarRows.subst_rows,RationalMonicGram.subst_element]

theorem automatic (p F m P Q h k d S v : PTm n) (e : ZT n)
    (hd : Γ ⊢[PRAAx] neg (dvd p (total F m P Q h k d))) (hn : Γ ⊢[PRAAx] le e.neg e.pos) :
    Γ ⊢[PRAAx] probe p F m P Q h k d S v e := by
  unfold probe exception
  ipra_enter [bad] with [hd,hn]
  ipra_cases bad as [divisor,negative] with [hd,hn]
  · exact .botE _ (hd.impE divisor)
  · exact le_lt_absurd _ hn negative

theorem bound (p F m P Q h k d S v : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (rational F m P Q h k d))
    (tests : Γ ⊢[PRAAx] probe p F m P Q h k d S v e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (rational F m P Q h k d))) (ZT.ofNat m*e) := by
  have shape := (ready F m (RationalPolynomialGram.gram P Q d h k) k (d+d) hm).andE₂.andE₂
  ipra_by_cases bad : exception p F m P Q h k d e with *
  · ipra_cases (tests.impE bad) as [basic,raised] with [hp,hm,hn,shape]
    · exact RationalMonicBasisTest.bound _ _ _ _ _ _ hp hm shape hn basic
    · exact RationalMonicIndexBound.bound _ _ _ _ _ _ _ hp hm shape hn raised
  · have ordinary := at_prime p F m P Q h k d S e hp hm (.impI (.botE _ (bad.wk.impE Prf.hyp0)))
    exact RationalMonicBasisTest.bound _ _ _ _ _ _ hp hm shape hn ordinary

theorem divisor (p F m P Q h k d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] dvd p (total F m P Q h k d)) :
    Γ ⊢[PRAAx] le p (total F m P Q h k d) := by
  have pos := positive (Γ := Γ) F m P Q h k d
  ipra_cases (zero_or_succ (total F m P Q h k d)) as [hz,hs] with [hp,hd,pos]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) hz pos)
  · exact dvd_le' (prime_eq_succ_pred hp) hd hs

#print axioms bound
#print axioms divisor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPrime

namespace LeanProofs.IPRA.Analysis.RationalMonicGramPrime

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalPrime
  (rational probe subst_rational automatic bound divisor)

end LeanProofs.IPRA.Analysis.RationalMonicGramPrime
