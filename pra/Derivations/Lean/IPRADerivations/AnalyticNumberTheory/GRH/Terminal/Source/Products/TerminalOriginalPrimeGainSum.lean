import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain
import IPRADerivations.Core.SumTactics

/-! The local finite gain is summed over the two original place
families. All sums read the same partner weights and far cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeGainSum

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength subst_binaryLength)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Signum (sg)
open TerminalLocalPrimeGain (positivePart row)
open TerminalOriginalPrimeGain (partner selected gainRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_multiplicity {m : ℕ} (σ : Fin n → PTm m) (d p e : PTm n) :
    Syn.subst σ (TerminalLocalPrimeGain.multiplicity d p e) =
      TerminalLocalPrimeGain.multiplicity (Syn.subst σ d) (Syn.subst σ p) (Syn.subst σ e) := by
  simp only [TerminalLocalPrimeGain.multiplicity,sg,subst_inst2,par,subst_ap1,
    subst_eqb,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,one,two]
ipra_subst positivePart [pw,quo,subst_ap2]
ipra_subst row [subst_multiplicity,subst_positivePart]

private theorem subst_gcd {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd,subst_ex2,PTm.subst_succ]

private theorem subst_partner {m : ℕ} (σ : Fin n → PTm m) (Q p e τ : PTm n) :
    Syn.subst σ (partner Q p e τ) = partner (Syn.subst σ Q) (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ τ) := by
  simp only [partner,subst_gcd,pw,rem,subst_ap2,subst_eqb,PTm.subst_mul,PTm.subst_add,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,one]
ipra_subst selected [sg,length,subst_ap2]
ipra_subst gainRow [subst_partner,subst_selected,PrimeRemainderPlaceWeights.subst_placeWeight,subst_row,fact]

/-- A record of the parameters held fixed in the place sums. The
second pair stores the near and far cutoffs. -/
def data (d p Q places x N b : PTm n) :=
  pairT (pairT d p) (pairT (pairT Q places) (pairT (pairT x N) b))

private def placeData (z Y τ : PTm n) := pairT z (pairT Y τ)

private def powerTerm (e y : PTm n) :=
  let z := fstT y
  let rhs := sndT z
  let lower := sndT rhs
  gainRow (fstT (fstT z)) (sndT (fstT z)) e
    (fstT (fstT rhs)) (sndT (fstT rhs)) (fstT (fstT lower)) (sndT (fstT lower)) (sndT lower)
    (fstT (sndT y)) (sndT (sndT y))

private def powerBody : PTm 2 := powerTerm (var 0) (var 1)

ipra_subst data
ipra_subst placeData
ipra_subst powerTerm [subst_gainRow]

theorem power_term_at (d p e Q places x N b Y τ : PTm n) :
    Γ ⊢[PRAAx] inst2 powerBody e (placeData (data d p Q places x N b) Y τ) ≐
      gainRow d p e Q places x N b Y τ := by
  simp only [powerBody,inst2,subst_powerTerm,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let z := data d p Q places x N b
  let y := placeData z Y τ
  let lo := pairT (pairT x N) b
  let hi := pairT (pairT Q places) lo
  have first : Γ ⊢[PRAAx] fstT (fstT y) ≐ pairT d p :=
    (congrFst (fst_pair z (pairT Y τ))).eqTrans (fst_pair (pairT d p) hi)
  have second : Γ ⊢[PRAAx] sndT (fstT y) ≐ hi :=
    (congrSnd (fst_pair z (pairT Y τ))).eqTrans (snd_pair (pairT d p) hi)
  have placesPair := (congrFst second).eqTrans (fst_pair (pairT Q places) lo)
  have lower := (congrSnd second).eqTrans (snd_pair (pairT Q places) lo)
  have cutoffs := (congrFst lower).eqTrans (fst_pair (pairT x N) b)
  have last : Γ ⊢[PRAAx] sndT y ≐ pairT Y τ := snd_pair z (pairT Y τ)
  unfold powerTerm
  ipra_congr (gainRow (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
    with [(congrFst first).eqTrans (fst_pair d p), (congrSnd first).eqTrans (snd_pair d p),
      .eqRefl e, (congrFst placesPair).eqTrans (fst_pair Q places),
      (congrSnd placesPair).eqTrans (snd_pair Q places), (congrFst cutoffs).eqTrans (fst_pair x N),
      (congrSnd cutoffs).eqTrans (snd_pair x N), (congrSnd lower).eqTrans (snd_pair (pairT x N) b),
      (congrFst last).eqTrans (fst_pair Y τ), (congrSnd last).eqTrans (snd_pair Y τ)] using [subst_gainRow]

def localSum (N z Y τ : PTm n) :=
  ap2 (sumF powerBody) (binaryLength N) (placeData z Y τ)

ipra_subst localSum [subst_binaryLength,subst_placeData]

/-- Reading the exact unit class modulo the field conductor. The
class-one mask tests the same class through reduction to the
original modulus. -/
def unitMask (Q τ : PTm n) := eqb (gcd τ Q) one
def classOneMask (q τ : PTm n) := eqb (rem τ q) (rem one q)

private def aBody : PTm 2 :=
  let τ := var 0
  let z := fstT (var 1)
  let s := sndT (var 1)
  let Q := fstT (fstT (sndT z))
  let cuts := fstT (sndT (sndT z))
  let N := sndT cuts
  unitMask Q τ*classOneMask (fstT s) τ*localSum N z (sndT s) τ

private def totalBody : PTm 2 :=
  let τ := var 0
  let z := var 1
  let rhs := sndT z
  let cuts := fstT (sndT rhs)
  let N := sndT cuts
  let W := PrimeRemainderPlaceWeights.placeWeight (selected (sndT (fstT rhs)) τ)
    (fstT cuts) N (sndT (sndT rhs))
  unitMask (fstT (fstT rhs)) τ*localSum N z W τ

/-- Twice the original `D.gain p`, at the common factorial
denominator. The two bounded sums run over residue representatives
of the `a`-places and of all unit places, with their respective
original source weights. -/
def gainNumerator (d p q Q places x N b m k : PTm n) :=
  let z := data d p Q places x N b
  m*(ap2 (sumF aBody) Q (pairT z (pairT q (x*b)))+k*ap2 (sumF totalBody) Q z)

#print axioms power_term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeGainSum
