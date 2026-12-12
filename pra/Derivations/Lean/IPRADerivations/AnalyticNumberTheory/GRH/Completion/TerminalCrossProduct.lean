import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCeiling
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianExponentialCeilingLogarithm
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! Multiply the paired completion determinants over the field
embeddings. A row of the input table consists of the common source
data and its left and right evaluations for one embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product qone_bounded)
open TerminalCompletionExponential (completionExponent)
open TerminalCrossCeiling (numerator denominator caps crossed subst_crossed)
open GaussianNameBounds (subst_U)
open GaussianExponentialCeilingLogarithm (subst_ceilingNumerator subst_ceilingDenominator)
open RationalIntegerNormalization (subst_normalize)
open RationalGaussianEmbedding (subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst numerator [subst_ceilingNumerator,subst_U,subst_embed,subst_normalize]
ipra_subst denominator [subst_ceilingDenominator,subst_U,subst_embed,subst_normalize]
ipra_subst completionExponent

def term (T c b N k i : PTm n) :=
  let u := entry T i
  crossed (fstT u) (fstT (sndT u)) (sndT (sndT u)) c b N k

def pair (T c b N k r D i : PTm n) (a e : ZT n) :=
  let u := entry T i
  caps (fstT u) (fstT (sndT u)) c b N k r D a e ⋏
  caps (fstT u) (sndT (sndT u)) c b N k r D a e

def conditions (T c b N k r D m : PTm n) (a e : ZT n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ pair (Syn.shift T) (Syn.shift c) (Syn.shift b)
    (Syn.shift N) (Syn.shift k) (Syn.shift r) (Syn.shift D) (var 0)
    (a.subst (fun i => var i.succ)) (e.subst (fun i => var i.succ)))

def pack (T c b N k : PTm n) := pairT T (pairT (pairT c b) (pairT N k))

def body : PTm 2 :=
  let z := sndT (var 1)
  term (fstT (var 1)) (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z)) (var 0)

def product (T c b N k m : PTm n) := qprod body m (pack T c b N k)

ipra_subst term [subst_entry,subst_crossed]
ipra_subst pack
ipra_subst product [subst_pack]

theorem body_at (T c b N k i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (pack T c b N k) ≐ term T c b N k i := by
  have h := snd_pair (Γ := Γ) T (pairT (pairT c b) (pairT N k))
  ipra_congr (term (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair T (pairT (pairT c b) (pairT N k)),h.fstE.fstE,h.fstE.sndE,h.sndE.fstE,h.sndE.sndE,.eqRefl i]
    using [body,inst2,pack,subst_term]

theorem multiply (f : PTm 2) (m x U V : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift U) (Syn.shift V))) :
    Γ ⊢[PRAAx] bounded (qprod f m x) (pw U m) (pw V m) := by
  ipra_induct_upto m (by simp [bounded,RationalArgmin.rationalLE,le_QF])
  · exact bound_congr (product_zero f x).eqSymm (pw_zero U).eqSymm (pw_zero V).eqSymm qone_bounded
  · ipra_step [ih,hi] with [hV]
    exact bound_congr (product_succ f _ _).eqSymm (pw_succ _ _).eqSymm (pw_succ _ _).eqSymm
      (bounded_product _ _ _ _ _ _ (pw_one_le hV _) hV ih (rows.allOpen.wk.wk.impE hi))

theorem bound (T c b N k r D p m : PTm n) (a e v : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le r k) (hD : Γ ⊢[PRAAx] le one D)
    (hV : Γ ⊢[PRAAx] le one (denominator D p v))
    (hv : Γ ⊢[PRAAx] zle (completionExponent k r a e) v)
    (h : Γ ⊢[PRAAx] conditions T c b N k r D m a e) :
    Γ ⊢[PRAAx] bounded (product T c b N k m) (pw (numerator D p v) m) (pw (denominator D p v) m) := by
  refine multiply body m (pack T c b N k) _ _ hV ?_
  ipra_enter [hi] with [hb,hc,hr,hD,hv] using [subst_pack,subst_completionExponent,subst_numerator,subst_denominator]
  ipra_scope i sh Δ shifting [T,c,b,N,k,r,D,p]
  have row := h.allOpen.wk.impE hi
  exact bound_congr (body_at T' c' b' N' k' i).eqSymm (.eqRefl _) (.eqRefl _)
    (TerminalCrossCeiling.bound _ _ _ c' b' N' k' r' D' p' _ _ _
      hb hc hr hD hv row.andE₁ row.andE₂)

#print axioms multiply
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossProduct
