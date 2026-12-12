import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedMatrix

/-! Sums on a single coordinate of a product grid. R indexes
the outer blocks, Z is the chosen side and N the stride. Each line
has indices (p·Z+l)·N+b for 0 ≤ l < Z. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTrace

open_ipra
open SpreadRamifiedDifference (column column_zero)
open SpreadRamifiedArray (unpack row transform transform_at subst_transform)
open SpreadRamifiedTensor (val_congr subst_val subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def index (Z N p b l : PTm n) := (p*Z+l)*N+b
def key (Z N p b x : PTm n) := pairT (pairT Z N) (pairT (pairT p b) x)

def atLine (l y : PTm n) :=
  let u := fstT y
  let v := fstT (sndT y)
  unpack.val (index (fstT u) (sndT u) (fstT v) (sndT v) l) (sndT (sndT y))

def body : ZB :=
  let a := atLine (var 0 : PTm 2) (var 1)
  ⟨a.pos,a.neg⟩

def trace (Z N p b x : PTm n) := body.sum Z (key Z N p b x)

ipra_subst index
ipra_subst key
ipra_subst atLine
ipra_subst trace

theorem body_at (Z N p b x l : PTm n) :
    ZT.toZ Γ (body.val l (key Z N p b x)) =
      ZT.toZ Γ (unpack.val (index Z N p b l) x) := by
  change ZT.toZ Γ (ZT.subst ![l,key Z N p b x] (atLine (var 0 : PTm 2) (var 1))) = _
  rw [subst_atLine]
  change ZT.toZ Γ (atLine l (key Z N p b x)) = _
  dsimp only [atLine,key]
  apply val_congr
  · ipra_pair_simp using [subst_index]
  · ipra_pair_simp

def zeroLine (Z N p b x : PTm n) := ZT.eq (trace Z N p b x) (ZT.natLit 0)
def zeroBlock (Z N p x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ zeroLine (Syn.shift Z) (Syn.shift N)
    (Syn.shift p) (var 0) (Syn.shift x))
def vanishes (Z N R x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶ zeroBlock (Syn.shift Z) (Syn.shift N) (var 0) (Syn.shift x))

ipra_subst zeroLine [ZT.eq,ZT.natLit]
ipra_subst zeroBlock [Syn.subst_shift,Syn.shift_subst]
ipra_subst vanishes [Syn.subst_shift,Syn.shift_subst]

theorem read (Z N R p b x : PTm n) (h : Γ ⊢[PRAAx] vanishes Z N R x)
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] zeroLine Z N p b x := by
  have outer : Γ ⊢[PRAAx] lt p R ⟶ zeroBlock Z N p x := by
    ipra_simpa_inst [vanishes,Fm.subst_imp,subst_lt,subst_zeroBlock] using h.allE p
  have inner : Γ ⊢[PRAAx] lt b N ⟶ zeroLine Z N p b x := by
    ipra_simpa_inst [zeroBlock,Fm.subst_imp,subst_lt,subst_zeroLine] using (outer.impE hp).allE b
  exact inner.impE hb

theorem first_line (z K b x : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hb : Γ ⊢[PRAAx] lt b K) :
    Γ ⊢[PRAAx] zeroLine (succ z) K zero b (transform K z x) := by
  apply ZT.derive
  refine Eq.trans ?_ (ZT.toZ_eq (column_zero row z (pairT (b*z) x)))
  apply ZB.toZ_sum_congr
  ipra_enter [hl] with [hK,hb] using [subst_key,subst_transform]
  apply ZT.derive
  rw [body_at]
  refine (val_congr unpack ?_ (.eqRefl _)).trans (transform_at _ _ _ _ _ hK hl hb)
  unfold index
  ipra_ring

theorem first (z K x : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] vanishes (succ z) K one (transform K z x) := by
  unfold vanishes
  ipra_enter [hp] with [hK] using [subst_zeroBlock,subst_transform]
  have e := le_antisymm (Order.le_of_lt_succ hp) (zero_le _)
  ipra_rw [e] using [subst_zeroBlock]
  unfold zeroBlock
  ipra_enter [hb] with [hK] using [subst_zeroLine,subst_transform]
  exact first_line _ _ _ _ hK hb

#print axioms first

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTrace
