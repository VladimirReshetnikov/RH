import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeMixedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleResponses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientTable

/-! # Fixed coefficient tables for translated polynomial samples

The selected part uses one weight vector across the table. The
auxiliary part ignores that vector. Both use the recovered group
column. Consequently the whole table is determined before sampling. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.Table (cell table table_lookup)
open RationalArithmetic (select select_one select_zero)
open TerminalCoefficientColumn (packets subst_packets selected_packet direct_packet)
open TerminalTracePacket (weights subst_weights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A W V L J B m c k N G X r w h j : PTm n} {b : PTm 2}

def sharedColumn (L J U S B m N G X r j : PTm n) :=
  select (Signum.sg (monus r j)) (sharedAuxiliary L U B m N G X)
    (sharedPrimary L J U S B m N G X)

def sharedBody : PTm 3 :=
  let a := fstT (var 2)
  let d := sndT (var 2)
  let t := fstT (fstT a)
  sharedColumn (fstT (fstT t)) (sndT (fstT t)) (cell (fstT (sndT a)) (var 0) (var 1))
    (fstT (sndT t)) (sndT (sndT t)) (sndT (fstT a)) (sndT (sndT a))
    (fstT (fstT d)) (sndT (fstT d)) (sndT d) (var 1)

def sharedFamily (L J P S B m c N k G X r : PTm n) :=
  let t := pairT (pairT L J) (pairT S B)
  table sharedBody c k (TerminalTraceFamily.data t m P N G X r)

def mixedPackets (b : PTm 2) (W V P S m c N k G X r w : PTm n) :=
  packets b (responseTable W P c N k G X r) (table (var 2) c k (matrix V S X one)) m G w c k r

ipra_subst sharedColumn
ipra_subst sharedFamily
ipra_subst mixedPackets

theorem shared_at (L J P S B m N G X r : PTm n) (hh : Γ ⊢[PRAAx] lt h c)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (sharedFamily L J P S B m c N k G X r) h j ≐
      sharedColumn L J (cell P h j) S B m N G X r j := by
  ipra_table hh hj [sharedBody,TerminalTraceFamily.data]

private theorem pass_selected (A m N G X : PTm n) {R U : PTm n} (e : Γ ⊢[PRAAx] R ≐ U) :
    Γ ⊢[PRAAx] TerminalTracePacket.packet A m R N G X ≐ TerminalTracePacket.packet A m U N G X := by
  ipra_rw [e]

private theorem pass_direct (A m N G X : PTm n) {R U : PTm n} (e : Γ ⊢[PRAAx] R ≐ U) :
    Γ ⊢[PRAAx] TerminalTraceFamily.auxiliary A m R N G X ≐ TerminalTraceFamily.auxiliary A m U N G X := by
  ipra_rw [e]

theorem mixed_cell (P S N X : PTm n)
    (v : Γ ⊢[PRAAx] faithful A W L m) (s : Γ ⊢[PRAAx] faithful A V J m)
    (e : Γ ⊢[PRAAx] weights A m (TerminalCoefficientColumn.column b m G w) G ≐ B)
    (hr : Γ ⊢[PRAAx] le r k) (hh : Γ ⊢[PRAAx] lt h c) (hj : Γ ⊢[PRAAx] lt j k) :
    let Q := mixedPackets b W V P S m c N k G X r w
    Γ ⊢[PRAAx] cell (TerminalTraceFamily.family A m Q c N k G X r) h j ≐
      cell (sharedFamily L J P S B m c N k G X r) h j := by
  intro Q
  refine Prf.eqTrans ?_ (shared_at _ _ _ _ _ _ _ _ _ _ hh hj).eqSymm
  let R := responseTable W P c N k G X r
  let Z := table (var 2) c k (matrix V S X one)
  have z : Γ ⊢[PRAAx] cell Z h j ≐ matrix V S X one := by ipra_table hh hj []
  unfold sharedColumn
  ipra_cases (lt_or_le j r) as [l,a] with [v,s,e,hr,hh,hj,z]
  · have p := Common.sg_of_one_le (Common.one_le_monus_of_lt j r l)
    refine (TerminalTraceFamily.selected A m Q c N k G X r h j hh hr l).eqTrans
      (Prf.eqTrans ?_ (select_one _ _ _ p).eqSymm)
    have y := responseTable_at W P N G X r hh hj
    unfold column at y
    have sel := select_one _ (direct W (cell P h j) N G) (selected W (cell P h j) N G X) p
    unfold selected at sel
    have u := y.eqTrans sel.fstE
    have t := selected_packet b R Z m G w hh hr l
    have pair := t.eqTrans (Common.congrPairT u (Common.congrPairT z (.eqRefl _)))
    exact (pass_selected A m N G X pair).eqTrans (shared_primary _ _ _ _ v s e)
  · have p := (Common.congrSg a).eqTrans Signum.sg_zero
    refine (TerminalTraceFamily.extra A m Q c N k G X r h j hh hj a).eqTrans
      (Prf.eqTrans ?_ (select_zero _ _ _ p).eqSymm)
    have t := direct_packet b R Z m G w hh hj a
    have pair := t.eqTrans (Common.congrPairT (responseTable_direct W P N G X hh hj a) (.eqRefl _))
    exact (pass_direct A m N G X pair).eqTrans (shared_auxiliary _ _ _ v e)

theorem mixed_family (P S c N X : PTm n)
    (v : Γ ⊢[PRAAx] faithful A W L m) (s : Γ ⊢[PRAAx] faithful A V J m)
    (e : Γ ⊢[PRAAx] weights A m (TerminalCoefficientColumn.column b m G w) G ≐ B)
    (hr : Γ ⊢[PRAAx] le r k) :
    let Q := mixedPackets b W V P S m c N k G X r w
    Γ ⊢[PRAAx] TerminalTraceFamily.family A m Q c N k G X r ≐
      sharedFamily L J P S B m c N k G X r := by
  dsimp only
  ipra_table_ext [hh,hj] with [v,s,e,hr] using [subst_faithful,subst_weights,
    TerminalCoefficientColumn.subst_column,TerminalTraceFamily.subst_family,subst_mixedPackets]
  exact mixed_cell _ _ _ _ v s e hr hh hj

#print axioms subst_sharedColumn
#print axioms subst_sharedFamily
#print axioms subst_mixedPackets
#print axioms shared_at
#print axioms pass_selected
#print axioms pass_direct
#print axioms mixed_cell
#print axioms mixed_family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
