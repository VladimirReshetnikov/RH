import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorReference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMargin

/-! Pass from finite source projections to the actual determinant
norm. Only one-sided coverage is needed. Each solver sample can
choose any nearby generator image, since both source estimates
hold at every label. The two lists need not be ordered alike. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSeparatedDeflation (separation)
open RationalGaussianEmbedding (embed)
open RationalMonicScalarNorm (norm)
open TerminalGeneratorFilling (filled filling)
open TerminalGeneratorHankel (images close)
open TerminalGeneratorMargin (ready strict demand sufficient)
open TerminalGeneratorProjection (query)
open TerminalGeneratorRank (denominator)
open TerminalGeneratorReference (sources referenceClasses height loss comparison)
open TerminalGramCompletion (side)
open TerminalTraceFamily (family)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

namespace TerminalGeneratorSide

def generator (A m H Q D R : PTm n) :=
  length A ≐ m ⋏ le one H ⋏ le one Q ⋏ images A m H ⋏ separation A Q ⋏
    le (denominator m H Q) D ⋏ close A m D ⋏ le R D

def hit (A m z R : PTm n) : Fm PTm n := .ex (lt (var 0) (Syn.shift m) ⋏
  distanceBounded (Syn.shift z) (entry (Syn.shift A) (var 0)) one (Syn.shift R))

def cover (A m Z R : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  hit (Syn.shift A) (Syn.shift m) (entry (Syn.shift Z) (var 0)) (Syn.shift R))

def reference (F P m i c b N k G X r : PTm n) :=
  filled F (referenceClasses P m i c N k G X r) c b N k

def bounds (F P m c b N k G X r L₀ M₀ : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  side w (reference (Syn.shift F) (Syn.shift P) (Syn.shift m) (var 0) (Syn.shift c) (Syn.shift b)
    (Syn.shift N) (Syn.shift k) (Syn.shift G) (Syn.shift X) (Syn.shift r))
      (Syn.shift b*Syn.shift c) (Syn.shift k) (Syn.shift r) zero (Syn.shift L₀) (Syn.shift M₀))

def runError (m H Q B G X N K : PTm n) := N*(K*loss m H Q B G X)
def runBound (B G X N K : PTm n) := N*(K*height B G X)
def price (m H Q B c b N K G X r L₀ M₀ L M : PTm n) :=
  demand (b*c) r (runError m H Q B G X N K) (runBound B G X N K) L₀ M₀ L M

ipra_subst generator
ipra_subst hit [Syn.subst_shift,Syn.shift_subst]
ipra_subst cover [Syn.subst_shift,Syn.shift_subst]
ipra_subst reference
ipra_subst bounds [Syn.subst_shift,Syn.shift_subst]
ipra_subst runError
ipra_subst runBound
ipra_subst price

theorem at_label (A F P m i c b N k G X r z H Q D R B K L₀ M₀ L M : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hX : Γ ⊢[PRAAx] le one X) (hr : Γ ⊢[PRAAx] le r k)
    (gen : Γ ⊢[PRAAx] generator A m H Q D R)
    (hf : Γ ⊢[PRAAx] filling F b N K) (src : Γ ⊢[PRAAx] sources A P m D B c N k G X r)
    (paid : Γ ⊢[PRAAx] ready (b*c) r (runError m H Q B G X N K) (runBound B G X N K) L₀ M₀ L M R)
    (h : Γ ⊢[PRAAx] bounds F P m c b N k G X r L₀ M₀)
    (hi : Γ ⊢[PRAAx] lt i m) (e : Γ ⊢[PRAAx] distanceBounded z (entry A i) one R) :
    Γ ⊢[PRAAx] TerminalThetaSamples.bound F (family A m P c N k G X r) (pred m) c b N k G X z r L M := by
  unfold generator at gen
  ipra_rcases gen as ⟨ha,hH,hQ,a,sep,pay,ok,hD⟩
  have hR := paid.andE₁
  have q : Γ ⊢[PRAAx] query A m H Q D i z R := by
    unfold query
    ipra_split! <;> assumption
  have records := comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hX hr src
  have rows := TerminalGeneratorFilling.rows _ _ _ _ _ _ _ _ _ _ _ hb hR hf records
  ipra_specialize h at i as point with [hi] using [bounds]
  exact TerminalGeneratorMargin.transfer _ _ _ _ _ _ _ _ _ _ _ _ (Common.one_le_mul _ _ hb hc)
    hr rows paid point

theorem at_point (A F P m c b N k G X r z H Q D R B K L₀ M₀ L M : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hX : Γ ⊢[PRAAx] le one X) (hr : Γ ⊢[PRAAx] le r k)
    (gen : Γ ⊢[PRAAx] generator A m H Q D R)
    (hf : Γ ⊢[PRAAx] filling F b N K) (src : Γ ⊢[PRAAx] sources A P m D B c N k G X r)
    (paid : Γ ⊢[PRAAx] ready (b*c) r (runError m H Q B G X N K) (runBound B G X N K) L₀ M₀ L M R)
    (h : Γ ⊢[PRAAx] bounds F P m c b N k G X r L₀ M₀) (found : Γ ⊢[PRAAx] hit A m z R) :
    Γ ⊢[PRAAx] TerminalThetaSamples.bound F (family A m P c N k G X r) (pred m) c b N k G X z r L M := by
  unfold hit at found
  ipra_obtain p := found with [hb,hc,hX,hr,gen,hf,src,paid,h]
  exact at_label _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hb hc hX hr gen hf src paid h p.andE₁ p.andE₂

theorem samples (A F P m c b N k G X r Z H Q D R B K L₀ M₀ L M : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hX : Γ ⊢[PRAAx] le one X) (hr : Γ ⊢[PRAAx] le r k)
    (gen : Γ ⊢[PRAAx] generator A m H Q D R) (cov : Γ ⊢[PRAAx] cover A m Z R)
    (hf : Γ ⊢[PRAAx] filling F b N K) (src : Γ ⊢[PRAAx] sources A P m D B c N k G X r)
    (paid : Γ ⊢[PRAAx] ready (b*c) r (runError m H Q B G X N K) (runBound B G X N K) L₀ M₀ L M R)
    (h : Γ ⊢[PRAAx] bounds F P m c b N k G X r L₀ M₀) :
    Γ ⊢[PRAAx] TerminalThetaSamples.samples F (family A m P c N k G X r) (pred m) c b N k G X Z m r L M := by
  unfold TerminalThetaSamples.samples
  ipra_enter [hs] with [hb,hc,hX,hr,gen,hf,src,paid,h]
  exact at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hb hc hX hr gen hf src paid h (cov.allOpen.wk.impE hs)

end TerminalGeneratorSide

namespace TerminalTraceGram.Data

open TerminalGeneratorSide (cover price samples)

variable (a : Data n)

def supplied (P r D B L₀ M₀ : PTm n) :=
  sources a.generator P a.degree D B a.classes a.coordinates a.columns a.group a.support r ⋏
  TerminalGeneratorSide.bounds a.filling P a.degree a.classes a.rows a.coordinates a.columns
    a.group a.support r L₀ M₀

theorem estimate_of_sources (r W L M U V H Q D R B K L₀ M₀ : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hc : Γ ⊢[PRAAx] le one a.classes)
    (hX : Γ ⊢[PRAAx] le one a.support) (hr : Γ ⊢[PRAAx] le r a.columns)
    (hs : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V)
    (sep : Γ ⊢[PRAAx] (a.field r).separable W)
    (pay : Γ ⊢[PRAAx] TerminalGramObservations.price a.columns r L M U V)
    (gen : Γ ⊢[PRAAx] TerminalGeneratorSide.generator a.generator a.degree H Q D R)
    (cov : Γ ⊢[PRAAx] cover a.generator a.degree ((a.field r).gramRoots W U V) R)
    (hf : Γ ⊢[PRAAx] TerminalGeneratorFilling.filling a.filling a.rows a.coordinates K)
    (hL : Γ ⊢[PRAAx] strict L₀ L) (hM : Γ ⊢[PRAAx] strict M₀ M)
    (late : Γ ⊢[PRAAx] le (price a.degree H Q B a.classes a.rows a.coordinates K
      a.group a.support r L₀ M₀ L M) R)
    (left : Γ ⊢[PRAAx] a.supplied a.conjugate r D B L₀ M₀)
    (right : Γ ⊢[PRAAx] a.supplied a.original r D B L₀ M₀) :
    Γ ⊢[PRAAx] bounded (embed (norm (a.field r).F (a.field r).D a.degree))
      (pw U a.degree) (pw V a.degree) := by
  have paid := sufficient _ _ _ _ _ _ _ _ _ hL hM late
  have each (P : PTm n) (s : Γ ⊢[PRAAx] a.supplied P r D B L₀ M₀) :
      Γ ⊢[PRAAx] a.bounds P r W L M U V :=
    samples _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hb hc hX hr gen cov hf s.andE₁ paid s.andE₂
  exact a.estimate r W L M U V hm hb hc hr hs hv sep pay (each _ left) (each _ right)

#print axioms TerminalGeneratorSide.samples
#print axioms estimate_of_sources

end TerminalTraceGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
