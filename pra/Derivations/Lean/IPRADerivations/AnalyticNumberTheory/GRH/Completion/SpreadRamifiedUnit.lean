import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedTensor

/-! Standard basis inputs and the signed matrix of the iterated
difference transform. The same decoder reads coefficients and output. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open SpreadRamifiedArray (unpack pack unpack_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def impulse := ZB.ofNat (eqb (var 1) (var 0))
def unitVector (N j : PTm n) := sequence (pack impulse) N j
def basis (c z f i j : PTm n) := unpack.val i (tensor c z f (unitVector (c*pw z f) j))

ipra_subst unitVector
@[simp] theorem subst_val {m : ℕ} (σ : Fin n → PTm m) (a : ZB) (i x : PTm n) :
    ZT.subst σ (a.val i x) = a.val (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [ZT.subst,ZB.val,subst_inst2]

ipra_subst basis

theorem unit_at (N j i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    ZT.toZ Γ (unpack.val i (unitVector N j)) = ZT.toZ Γ (ZT.ofNat (eqb i j)) := by
  have h := unpack_at impulse i i (unitVector N j) j (sequence_decode _ hi)
  have e : impulse.val i j = ZT.ofNat (eqb j i) := by
    simp [impulse,ZB.ofNat,ZB.val,inst2,ZT.ofNat,eqb]
  rw [h,e,ZT.toZ_ofNat,ZT.toZ_ofNat]
  exact natEq (congrMonus (.eqRefl _) (add_comm _ _))

/-- One summand of the matrix product at an intermediate stage. -/
def term (c z f k i x j : PTm n) :=
  unpack.val i (stage c z f (unitVector (c*pw z f) j) k) * unpack.val j x

def payload (c z f k i x : PTm n) :=
  pairT (pairT c z) (pairT (pairT f k) (pairT i x))

def data (c z f i x : PTm n) := payload c z f f i x

ipra_subst term
ipra_subst payload
ipra_subst data

def evaluate (j y : PTm n) :=
  let p := fstT y
  let q := fstT (sndT y)
  let r := sndT (sndT y)
  term (fstT p) (sndT p) (fstT q) (sndT q) (fstT r) (sndT r) j

ipra_subst evaluate

def combination : ZB :=
  let a := evaluate (var 0 : PTm 2) (var 1)
  ⟨a.pos,a.neg⟩

theorem evaluate_at (j y : PTm n) : combination.val j y = evaluate j y := by
  change ZT.subst ![j,y] (evaluate (var 0 : PTm 2) (var 1)) = _
  rw [subst_evaluate]
  rfl

theorem val_congr (a : ZB) {i i' x x' : PTm n} (hi : Γ ⊢[PRAAx] i ≐ i')
    (hx : Γ ⊢[PRAAx] x ≐ x') :
    ZT.toZ Γ (a.val i x) = ZT.toZ Γ (a.val i' x') := by
  rw [ZB.toZ_val,ZB.toZ_val,natEq (congrInst2 a.pos hi hx),natEq (congrInst2 a.neg hi hx)]

theorem term_at (c z f k i x j : PTm n) :
    ZT.toZ Γ (combination.val j (payload c z f k i x)) =
      ZT.toZ Γ (term c z f k i x j) := by
  rw [evaluate_at]
  dsimp only [evaluate,payload,term]
  rw [ZT.toZ_mul,ZT.toZ_mul]
  apply congrArg₂ (· * ·)
  · apply val_congr
    · ipra_pair_simp
    · ipra_pair_simp using [subst_stage,subst_unitVector]
  · apply val_congr _ (.eqRefl _)
    ipra_pair_simp

theorem combination_at (c z f i x j : PTm n) :
    ZT.toZ Γ (combination.val j (data c z f i x)) =
      ZT.toZ Γ (basis c z f i j * unpack.val j x) :=
  term_at c z f f i x j

#print axioms unit_at
#print axioms combination_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor
