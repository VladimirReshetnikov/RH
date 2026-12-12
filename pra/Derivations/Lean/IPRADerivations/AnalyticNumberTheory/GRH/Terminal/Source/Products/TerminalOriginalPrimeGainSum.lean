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
  simp only [partner,TerminalOriginalPrimeGain.partnerAt,subst_gcd,pw,rem,subst_ap2,subst_eqb,PTm.subst_mul,PTm.subst_add,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,one]
ipra_subst selected [sg,length,subst_ap2]
ipra_subst gainRow [subst_partner,subst_selected,PrimeRemainderPlaceWeights.subst_placeWeight,subst_row,fact]

/-- A record of the parameters held fixed in the place sums. The
second pair stores the near and far cutoffs. -/
def data (d p Q places x N b : PTm n) :=
  pairT (pairT d p) (pairT (pairT Q places) (pairT (pairT x N) b))

def placeData (z Y τ : PTm n) := pairT z (pairT Y τ)

private def powerTerm (e y : PTm n) :=
  let z := fstT y
  let rhs := sndT z
  let lower := sndT rhs
  gainRow (fstT (fstT z)) (sndT (fstT z)) e
    (fstT (fstT rhs)) (sndT (fstT rhs)) (fstT (fstT lower)) (sndT (fstT lower)) (sndT lower)
    (fstT (sndT y)) (sndT (sndT y))

def powerBody : PTm 2 := powerTerm (var 0) (var 1)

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

/-- The class-one place contribution, including its unit mask. -/
def aBody : PTm 2 :=
  let τ := var 0
  let z := fstT (var 1)
  let s := sndT (var 1)
  let Q := fstT (fstT (sndT z))
  let cuts := fstT (sndT (sndT z))
  let N := sndT cuts
  unitMask Q τ*classOneMask (fstT s) τ*localSum N z (sndT s) τ

/-- The contribution of every unit place at its own selected weight. -/
def totalBody : PTm 2 :=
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

private theorem local_zero_after_far (d p Q places x N b Y τ : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (hY : Γ ⊢[PRAAx] le Y (x*b)) (large : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] localSum N (data d p Q places x N b) Y τ ≐ zero := by
  unfold localSum
  refine sum_zero_of_all powerBody _ ?_ _
  ipra_enter with [hQ,hp,hx,hN,hb,div,hY,large]
  simpa only [Syn.shift,subst_data,subst_placeData] using
    (power_term_at (Γ := Γ.map Fm.shift) (Syn.shift d) (Syn.shift p) (var 0) (Syn.shift Q)
      (Syn.shift places) (Syn.shift x) (Syn.shift N) (Syn.shift b) (Syn.shift Y) (Syn.shift τ)).eqTrans
      (TerminalOriginalPrimeGain.zero_after_far _ _ _ _ _ _ _ _ _ _ hQ hp hx hN hb div hY large)

private theorem subst_unitMask {m : ℕ} (σ : Fin n → PTm m) (Q τ : PTm n) :
    Syn.subst σ (unitMask Q τ) = unitMask (Syn.subst σ Q) (Syn.subst σ τ) := by
  simp only [unitMask,subst_eqb,subst_gcd,PTm.subst_succ,PTm.subst_zero,one]
ipra_subst classOneMask [rem,subst_ap2]

private theorem a_body_at (d p q Q places x N b τ : PTm n) :
    Γ ⊢[PRAAx] inst2 aBody τ (pairT (data d p Q places x N b) (pairT q (x*b))) ≐
      unitMask Q τ*classOneMask q τ*localSum N (data d p Q places x N b) (x*b) τ := by
  simp only [inst2,aBody,PTm.subst_mul,subst_unitMask,subst_classOneMask,subst_localSum,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let z := data d p Q places x N b
  let r := pairT (pairT Q places) (pairT (pairT x N) b)
  let v := pairT q (x*b)
  let y := pairT z v
  have zRead : Γ ⊢[PRAAx] fstT y ≐ z := fst_pair z v
  have vRead : Γ ⊢[PRAAx] sndT y ≐ v := snd_pair z v
  have rRead := (congrSnd zRead).eqTrans (snd_pair (pairT d p) r)
  have QRead := (congrFst ((congrFst rRead).eqTrans (fst_pair (pairT Q places) (pairT (pairT x N) b)))).eqTrans
    (fst_pair Q places)
  have cutRead := (congrFst ((congrSnd rRead).eqTrans (snd_pair (pairT Q places) (pairT (pairT x N) b)))).eqTrans
    (fst_pair (pairT x N) b)
  have NRead := (congrSnd cutRead).eqTrans (snd_pair x N)
  have qRead := (congrFst vRead).eqTrans (fst_pair q (x*b))
  have yRead := (congrSnd vRead).eqTrans (snd_pair q (x*b))
  ipra_congr (unitMask (var 0) (var 1)*classOneMask (var 2) (var 1)*
      localSum (var 3) (var 4) (var 5) (var 1) : PTm 6)
    with [QRead,.eqRefl τ,qRead,NRead,zRead,yRead] using [subst_unitMask,subst_classOneMask,subst_localSum]

private theorem total_body_at (d p Q places x N b τ : PTm n) :
    Γ ⊢[PRAAx] inst2 totalBody τ (data d p Q places x N b) ≐
      unitMask Q τ*localSum N (data d p Q places x N b)
        (PrimeRemainderPlaceWeights.placeWeight (selected places τ) x N b) τ := by
  simp only [inst2,totalBody,PTm.subst_mul,subst_unitMask,subst_localSum,subst_fstT,subst_sndT,
    PrimeRemainderPlaceWeights.subst_placeWeight,subst_selected,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let r := pairT (pairT Q places) (pairT (pairT x N) b)
  have rRead : Γ ⊢[PRAAx] sndT (data d p Q places x N b) ≐ r := snd_pair (pairT d p) r
  have address := (congrFst rRead).eqTrans (fst_pair (pairT Q places) (pairT (pairT x N) b))
  have bounds := (congrSnd rRead).eqTrans (snd_pair (pairT Q places) (pairT (pairT x N) b))
  have cuts := (congrFst bounds).eqTrans (fst_pair (pairT x N) b)
  have qRead := (congrFst address).eqTrans (fst_pair Q places)
  have placesRead := (congrSnd address).eqTrans (snd_pair Q places)
  have xRead := (congrFst cuts).eqTrans (fst_pair x N)
  have nRead := (congrSnd cuts).eqTrans (snd_pair x N)
  have bRead := (congrSnd bounds).eqTrans (snd_pair (pairT x N) b)
  ipra_congr (unitMask (var 0) (var 1)*localSum (var 2) (var 3)
      (PrimeRemainderPlaceWeights.placeWeight (selected (var 4) (var 1)) (var 5) (var 2) (var 6))
      (var 1) : PTm 7)
    with [qRead,.eqRefl τ,nRead,.eqRefl _,placesRead,xRead,bRead]
    using [subst_unitMask,subst_localSum,PrimeRemainderPlaceWeights.subst_placeWeight,subst_selected]

/-- The aggregate of the original place gains vanishes at or above
the far cutoff. -/
theorem zero_after_far (d p q Q places x N b m k : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b)
    (large : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] gainNumerator d p q Q places x N b m k ≐ zero := by
  let z := data d p Q places x N b
  have first : Γ ⊢[PRAAx] ap2 (sumF aBody) Q (pairT z (pairT q (x*b))) ≐ zero := by
    refine sum_zero_of_all aBody _ ?_ Q
    ipra_enter with [hQ,hp,hx,hN,hb,div,large]
    have read := a_body_at (Γ := Γ.map Fm.shift) (Syn.shift d) (Syn.shift p) (Syn.shift q)
      (Syn.shift Q) (Syn.shift places) (Syn.shift x) (Syn.shift N) (Syn.shift b) (var 0)
    have zeroAt := local_zero_after_far (Syn.shift d) (Syn.shift p) (Syn.shift Q) (Syn.shift places)
      (Syn.shift x) (Syn.shift N) (Syn.shift b) _ (var 0) hQ hp hx hN hb div
      (le_refl (Syn.shift x*Syn.shift b)) large
    simpa only [z,Syn.shift,subst_pairT,subst_data,PTm.subst_mul] using
      read.eqTrans ((congrMul (.eqRefl _) zeroAt).eqTrans (mul_zero _))
  have total : Γ ⊢[PRAAx] ap2 (sumF totalBody) Q z ≐ zero := by
    refine sum_zero_of_all totalBody z ?_ Q
    ipra_enter with [hQ,hp,hx,hN,hb,div,large]
    have read := total_body_at (Γ := Γ.map Fm.shift) (Syn.shift d) (Syn.shift p)
      (Syn.shift Q) (Syn.shift places) (Syn.shift x) (Syn.shift N) (Syn.shift b) (var 0)
    let member := selected (Syn.shift places) (var 0)
    have bounds := PrimeRemainderPlaceWeights.place_weight_bounds member _ _ _ _ hQ hx hN hb div
    have hW := le_trans bounds.andE₂.andE₂.andE₁
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (Syn.shift b) hx))
    have zeroAt := local_zero_after_far (Syn.shift d) (Syn.shift p) (Syn.shift Q) (Syn.shift places)
      (Syn.shift x) (Syn.shift N) (Syn.shift b) _ (var 0) hQ hp hx hN hb div hW large
    simpa only [z,Syn.shift,subst_data] using
      read.eqTrans ((congrMul (.eqRefl _) zeroAt).eqTrans (mul_zero _))
  unfold gainNumerator
  exact (congrMul (.eqRefl m) (congrAdd first (congrMul (.eqRefl k) total))).eqTrans (by ipra_ring)

#print axioms zero_after_far
#print axioms power_term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeGainSum
