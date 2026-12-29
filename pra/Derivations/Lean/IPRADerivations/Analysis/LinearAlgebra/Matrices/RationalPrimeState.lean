import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuotientStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantMonic
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.PrimeQuotientDescent

/-! # Descent from a singular monic operator in prime dimension

Keep a polynomial and a nonempty quotient. If the new relation has
smaller degree, restart on the full space. Otherwise retain the old
polynomial and remove the cyclic subspace just found. Primality and
the divisibility invariant rule out removing the entire space. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 38500

namespace LeanProofs.IPRA.Analysis.RationalPrimeSplitting

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.PrimeQuotientDescent
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalBlockAlgebraDeterminant
open RationalBlockKrylov (monic subst_monic)
open RationalBlockRank (count subst_count count_dimensions)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra
open RationalQuotientRemoval

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K C Q U m h d st : PTm n}

def pack (d C Q : PTm n) := pairT d (pairT C Q)
def deg (st : PTm n) := fstT st
def coef (st : PTm n) := fstT (sndT st)
def remnant (st : PTm n) := sndT (sndT st)

def valid (E a K m h st : PTm n) :=
  let d := deg st
  let Q := remnant st
  le one d ⋏ lt d m ⋏ singularMonic E a K (coef st) m h d ⋏
    quotient E a K Q m h ⋏ le one (count Q m m h) ⋏ progress m d (count Q m m h)

def measure (m h st : PTm n) := fuel m (deg st) (count (remnant st) m m h)

def vanishes (K m h st : PTm n) :=
  let b := m*h
  matEq (power (monic K (coef st) m h (deg st)) b b) (zeroMat b b) b b

def finished (K m h st : PTm n) := (deg st ≐ one) ⋎ neg (vanishes K m h st)

def proposal (K m h st : PTm n) :=
  let Q := remnant st
  let C := coef st
  let d := deg st
  let s := nextDegree K Q C m h d
  sel (eqb s d) (pack d C (nextQuotient K Q C m h d))
    (pack s (nextCoeff K Q C m h d) (identityMat (m*h)))

ipra_subst pack [subst_pairT]
ipra_subst deg
ipra_subst coef
ipra_subst remnant
ipra_subst valid [subst_deg,subst_coef,subst_remnant,subst_singularMonic,subst_quotient,
  subst_count,subst_progress]
ipra_subst measure [subst_deg,subst_remnant,subst_count,subst_fuel]
ipra_subst vanishes [subst_matEq,subst_power,subst_monic,subst_deg,subst_coef,subst_zeroMat]
ipra_subst finished [subst_deg,subst_vanishes]
ipra_subst proposal [sel,subst_pack,subst_nextDegree,subst_nextCoeff,subst_nextQuotient,
  subst_deg,subst_coef,subst_remnant,subst_identityMat]

theorem valid_pack (pos : Γ ⊢[PRAAx] le one d) (small : Γ ⊢[PRAAx] lt d m)
    (hc : Γ ⊢[PRAAx] singularMonic E a K C m h d)
    (hq : Γ ⊢[PRAAx] quotient E a K Q m h)
    (live : Γ ⊢[PRAAx] le one (count Q m m h))
    (div : Γ ⊢[PRAAx] progress m d (count Q m m h)) :
    Γ ⊢[PRAAx] valid E a K m h (pack d C Q) := by
  dsimp only [valid,deg,coef,remnant,pack]
  ipra_rw* [fst_pair,snd_pair] using [subst_singularMonic,subst_quotient,subst_count,subst_progress]
  exact .andI pos (.andI small (.andI hc (.andI hq (.andI live div))))

theorem measure_pack (m h d C Q : PTm n) :
    Γ ⊢[PRAAx] measure m h (pack d C Q) ≐ fuel m d (count Q m m h) := by
  unfold measure deg remnant pack
  ipra_rw* [fst_pair,snd_pair] using [subst_count,subst_fuel]

theorem start (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (pos : Γ ⊢[PRAAx] le one d) (small : Γ ⊢[PRAAx] lt d m)
    (hc : Γ ⊢[PRAAx] singularMonic E a K C m h d) :
    Γ ⊢[PRAAx] valid E a K m h (pack d C (identityMat (m*h))) := by
  have full := count_identity (m := m) hh field
  refine valid_pack pos small hc (identity_quotient (isRatField_comm field).andE₁)
    (le_congr (.eqRefl _) full.eqSymm (le_trans pos (le_of_lt small))) ?_
  ipra_rw [full] using [subst_progress]
  exact initial _ _

theorem measure_bound (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (ok : Γ ⊢[PRAAx] valid E a K m h st) :
    Γ ⊢[PRAAx] le (measure m h st) (fuel m m m) :=
  fuel_bound (le_of_lt ok.andE₂.andE₁)
    (count_dimensions hh field ok.andE₂.andE₂.andE₂.andE₁.andE₁).andE₁

theorem retain (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] prime m) (ok : Γ ⊢[PRAAx] valid E a K m h st)
    (hd : Γ ⊢[PRAAx] le two (deg st))
    (hu : Γ ⊢[PRAAx] quotient E a K U m h)
    (drop : Γ ⊢[PRAAx] count U m m h + deg st ≐ count (remnant st) m m h) :
    let t := pack (deg st) (coef st) U
    Γ ⊢[PRAAx] valid E a K m h t ⋏ lt (measure m h t) (measure m h st) := by
  ipra_obtain ⟨pos,small,hc,q,_,div⟩ := ok
  have bound := (count_dimensions hh field q.andE₁).andE₁
  have next := advance hp hd small bound drop div
  exact .andI (valid_pack pos small hc hu next.andE₁ next.andE₂)
    (lt_congr (measure_pack _ _ _ _ _).eqSymm (.eqRefl _) (fuel_remove m pos drop))

theorem restart {s D : PTm n} (hh : Γ ⊢[PRAAx] le one h)
    (field : Γ ⊢[PRAAx] isRatField E a h) (ok : Γ ⊢[PRAAx] valid E a K m h st)
    (pos : Γ ⊢[PRAAx] le one s) (smaller : Γ ⊢[PRAAx] lt s (deg st))
    (hc : Γ ⊢[PRAAx] singularMonic E a K D m h s) :
    let t := pack s D (identityMat (m*h))
    Γ ⊢[PRAAx] valid E a K m h t ⋏ lt (measure m h t) (measure m h st) := by
  refine .andI (start hh field pos (lt_of_le_of_lt (le_of_lt smaller) ok.andE₂.andE₁) hc) ?_
  ipra_rw [measure_pack,count_identity (m := m) hh field] using [subst_fuel]
  exact fuel_restart m (count (remnant st) m m h) smaller

theorem proposal_spec (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] prime m) (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (ok : Γ ⊢[PRAAx] valid E a K m h st) (hd : Γ ⊢[PRAAx] le two (deg st))
    (nil : Γ ⊢[PRAAx] vanishes K m h st) :
    let t := proposal K m h st
    Γ ⊢[PRAAx] valid E a K m h t ⋏ lt (measure m h t) (measure m h st) := by
  have data := ok.andE₂.andE₂
  ipra_obtain ⟨pos,bound,rel,hu,drop⟩ := reduction hh field hk data.andE₂.andE₁
    data.andE₂.andE₂.andE₁ data.andE₁.andE₁ nil
  unfold proposal
  ipra_rcases lt_or_eq_of_le bound as smaller | same with [hh,field,hp,ok,hd,pos,rel,hu,drop]
  · ipra_rw [sel_zero (eqb_of_ne (Common.ne_of_lt smaller))] using [subst_valid,subst_measure]
    exact restart hh field ok pos smaller rel
  · ipra_rw [sel_one (eqb_of_eq same)] using [subst_valid,subst_measure]
    exact retain hh field hp ok hd hu ((congrAdd (.eqRefl _) same.eqSymm).eqTrans drop)

#print axioms valid_pack
#print axioms measure_pack
#print axioms start
#print axioms measure_bound
#print axioms retain
#print axioms restart
#print axioms proposal_spec

end LeanProofs.IPRA.Analysis.RationalPrimeSplitting
