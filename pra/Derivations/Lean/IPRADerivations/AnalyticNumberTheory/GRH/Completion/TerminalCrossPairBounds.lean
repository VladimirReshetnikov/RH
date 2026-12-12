import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPair
import IPRADerivations.Core.RewriteTactics

/-! Control both polynomial tables at the actual solver points with
one rational entry cap for each cohort. Two numerical exponential
comparisons, independent of the field degree, then suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalGaussianEmbedding (embed subst_embed)
open RationalIntegerNormalization (normalize subst_normalize)
open TerminalCrossColumn (entries test observed subst_entries subst_test)
open TerminalCrossStack (block identity subst_block subst_identity)
open TerminalCrossTest (rows)
open TerminalSourceShortNorm (subst_sourceShortNorm)

namespace TerminalCrossPairBounds

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst TerminalCrossTest.observed [TerminalCrossObservation.subst_test,
  TerminalWeightedGramNamedCovolume.subst_singleData,GaussianNameBounds.subst_U]
ipra_subst rows [subst_lt,subst_le,subst_observed,subst_embed,subst_sourceShortNorm,
  Syn.subst_shift,Syn.shift_subst,PTm.subst_monus]

def columns (P d h k r z A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶
    ((lt (var 0) (Syn.shift r) ⟶ entries (Syn.shift P) (Syn.shift d) (Syn.shift h)
      (var 0) (Syn.shift z) (Syn.shift A) (Syn.shift B)) ⋏
     (le (Syn.shift r) (var 0) ⟶ entries (Syn.shift P) (Syn.shift d) (Syn.shift h)
      (var 0) (Syn.shift z) (Syn.shift C) (Syn.shift D))))

def samples (P Q d h k r X m A B C D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶
    (columns (Syn.shift P) (Syn.shift d) (Syn.shift h) (Syn.shift k) (Syn.shift r)
      (entry (Syn.shift X) (var 0)) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D) ⋏
    columns (Syn.shift Q) (Syn.shift d) (Syn.shift h) (Syn.shift k) (Syn.shift r)
      (entry (Syn.shift X) (var 0)) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift D)))

def prices (h k r p y z A B C D : PTm n) :=
  le one B ⋏ le one D ⋏ test h A B r p y ⋏ test h C D (monus k r) p z

ipra_subst prices [subst_test]

theorem side (left : Bool) (P d h k r u p y z A B C D F X : PTm n)
    (hF : Γ ⊢[PRAAx] F ≐ identity) (hX : Γ ⊢[PRAAx] X ≐ block left P d h k u)
    (tests : Γ ⊢[PRAAx] prices h k r p y z A B C D)
    (bounds : Γ ⊢[PRAAx] columns P d h k r u A B C D) :
    Γ ⊢[PRAAx] rows F X h one one k r p y z := by
  ipra_rw [hF,hX] using [subst_rows]
  unfold rows
  ipra_enter [hi] with [tests] using [subst_prices,subst_identity,subst_block]
  unfold prices at tests
  ipra_rcases tests as ⟨hB,hD,short,aux⟩
  have pair := bounds.allOpen.wk.impE hi
  ipra_split
  · exact .impI (observed left _ _ _ _ _ _ _ _ _ _ _ hi.wk hB.wk (pair.andE₁.wk.impE Prf.hyp0) short.wk)
  · exact .impI (observed left _ _ _ _ _ _ _ _ _ _ _ hi.wk hD.wk (pair.andE₂.wk.impE Prf.hyp0) aux.wk)

theorem inspected (P Q d h k r X m H p A B C D : PTm n) (a e : ZT n)
    (tests : Γ ⊢[PRAAx] prices h k r p (embed (normalize a H)) (embed (normalize e H)) A B C D)
    (bounds : Γ ⊢[PRAAx] samples P Q d h k r X m A B C D) :
    Γ ⊢[PRAAx] TerminalCrossTest.table (TerminalCrossGrid.table P Q d h k X m)
      h one one k r H p m a e := by
  unfold TerminalCrossTest.table
  ipra_enter [hi] with [tests] using [subst_prices,subst_embed,subst_normalize,TerminalCrossGrid.subst_table]
  ipra_scope i sh Δ shifting [P,Q,d,h,k,X,m]
  have read := TerminalCrossGrid.read P' Q' d' h' k' X' m' i hi
  unfold TerminalCrossGrid.row at read
  have both := bounds.allOpen.wk.impE hi
  exact .andI
    (side true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ read.fstE read.sndE.fstE tests both.andE₁)
    (side false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ read.fstE read.sndE.sndE tests both.andE₂)

#print axioms inspected

end TerminalCrossPairBounds

namespace TerminalCrossPair.Data

open TerminalCrossPairBounds (samples prices inspected)

variable {Γ : List (Fm PTm 1)} (a : Data)

def bounds (r : PTm 1) (b : ZT 1) (p A B C D : PTm 1) :=
  le one a.h ⋏ le r a.k ⋏
    prices a.h a.k r p (embed (normalize (a.selected r b) a.denominator))
      (embed (normalize a.e a.denominator)) A B C D ⋏
    samples a.P a.Q a.d a.h a.k r (a.roots r b) a.degree A B C D

theorem rows_of_bounds (r : PTm 1) (b : ZT 1) (p A B C D : PTm 1)
    (h : Γ ⊢[PRAAx] a.bounds r b p A B C D) : Γ ⊢[PRAAx] a.rows r b p :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (inspected a.P a.Q a.d a.h a.k r (a.roots r b)
    a.degree a.denominator p A B C D (a.selected r b) a.e h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂))

#print axioms rows_of_bounds

end TerminalCrossPair.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
