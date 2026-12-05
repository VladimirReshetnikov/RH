import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealPrimeMargin

/-! Uniform budgets for iterating principal prime stripping on the
actual counted mesh. At every abscissa in [1/2,1), the original cutoff
and original root clock pay polynomially in the full modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSievePrecision

open_ipra
open LeanProofs.IPRA.Analysis
open RationalNonnegativePowerOrder (natural_power_order_reflect)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (precision)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage activeShell suffixPrecision)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor)
open PrincipalTaylorOuterRows (samplingClock)
open RawCharacterPrunedSampling (shortCutoff inputPrecision)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- For a/b≥1/2 the actual integer root at N≥E² is at most 2^K/E. -/
theorem square_weight (K a b E N : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (pos : Γ ⊢[PRAAx] le one E)
    (range : Γ ⊢[PRAAx] le (E*E) N) :
    Γ ⊢[PRAAx] le (E*rootWeight K a b N) (unit K) := by
  let w := rootWeight K a b N
  have sq : Γ ⊢[PRAAx] pw E (two*a) ≐ pw (E*E) a := (pw_pow E two a).eqSymm.eqTrans
    (congrAp2 powF (.eqRefl a) (Common.pw_two E))
  have factors := le_trans (pw_le_pw_exp pos half) (le_congr sq.eqSymm (.eqRefl _) (pw_le_pw a range))
  have raw := rw_spec_le (Γ := Γ) K a b N hb
  apply natural_power_order_reflect _ _ _ hb
  have ordered := mul_le_mul_left (pw w b) factors
  exact le_trans (le_congr ((mul_comm _ _).eqTrans (pw_mul_bases E w b).eqSymm) (.eqRefl _) ordered)
    (le_congr (.eqRefl _) (pw_pow two K b).eqSymm raw)

/-- The exact report pays 512 q³ N² rounding units and also makes the
weight at the shortest cutoff F=2^(2t) smaller than 2^K/(128 q⁴). -/
theorem prescribed (q J L a b : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a)
    (left : Γ ⊢[PRAAx] lt a b) (half : Γ ⊢[PRAAx] le b (two*a)) :
    let k := prescribedStage q J L
    let s := workingPrecision q J (precision q J L)
    let t := activeShell q J s k
    let F := unit (two*t)
    let N := shortCutoff q t
    let B := binaryLength q+two*t
    let P := inputPrecision s N
    let K := samplingClock q J k B P b
    Γ ⊢[PRAAx] le (num 512*pw q (num 3)*(N*N)) (unit K) ⋏
      le (num 128*pw q (num 4)*rootWeight K a b F) (unit K) := by
  intro k s t F N B P K
  let m := meshExponent q J L
  let v := majorantBits q J
  let x := binaryLength N
  let C := binaryLength (PrincipalTaylorOuterAgreement.comparisonCost q (anchor J))
  let j := binaryLength (num 128*L)
  let T := RawCharacterCommonTaylorRow.observationClockAtRadius P B (anchor J) (termCountFor q J k)
  have caps := majorant_caps q J hq
  have cap : Γ ⊢[PRAAx] le q (unit v) := le_trans (le_succ_self q) caps.andE₂.andE₂
  have spos : Γ ⊢[PRAAx] le (num 9+num 4*v) s := by
    change Γ ⊢[PRAAx] le (num 9+num 4*v) (succ (v*(num 13+num 11*(j+num 5)))+two+C)
    ipra_le sl caps.andE₁+63*sl (zero_le v)+11*sl (zero_le (v*j))+sl (zero_le C)+sl (zero_le (num 12))
  have tp : Γ ⊢[PRAAx] le P T := le_trans (le_add_right _ _) (le_add_right _ _)
  have b2 : Γ ⊢[PRAAx] le two b := le_trans (Common.succ_le_succ ha) left
  have bclock : Γ ⊢[PRAAx] le (two*P) (T*b) := le_trans (mul_le_mul_left two tp)
    (le_congr (mul_comm T two) (.eqRefl _) (mul_le_mul_left T b2))
  have pre : Γ ⊢[PRAAx] le (num 9+v*num 3+(x+x)) (two*P) := by
    change Γ ⊢[PRAAx] le (num 9+v*num 3+(x+x)) (two*(s+x))
    ipra_le 2*sl spos+sl (zero_le (num 9))+5*sl (zero_le v)
  have due : Γ ⊢[PRAAx] le (num 9+v*num 3+(x+x)) K := le_trans pre
    (le_trans bclock (le_trans (le_succ_self _) (le_add_right _ _)))
  have ncap := (binary_length_correct (Γ := Γ) N).andE₁
  have cub := le_congr (.eqRefl _) (pw_pow two v (num 3)) (pw_le_pw (num 3) cap)
  have dyad : Γ ⊢[PRAAx] num 512*unit (v*num 3)*(unit x*unit x) ≐ unit (num 9+v*num 3+(x+x)) :=
    (congrMul ((congrMul (pw_numeral 2 9).eqSymm (.eqRefl _)).eqTrans (pw_add two _ _).eqSymm)
      (pw_add two x x).eqSymm).eqTrans (pw_add two _ _).eqSymm
  refine .andI (le_trans (le_congr (.eqRefl _) dyad (Common.mul_le_mul (mul_le_mul_left (num 512) cub)
    (Common.mul_le_mul ncap ncap))) (unit_monotone due)) ?_
  let E := num 128*pw q (num 4)
  have slow : Γ ⊢[PRAAx] le (num 7+v*num 4) t := by
    change Γ ⊢[PRAAx] le (num 7+v*num 4) (num 5*(s+binaryLength (termCountFor q J k)))
    ipra_le sl spos+sl (zero_le two)+4*sl (zero_le s)+5*sl (zero_le (binaryLength (termCountFor q J k)))
  have ecap : Γ ⊢[PRAAx] le E (unit t) := le_trans
    (le_congr (.eqRefl _) (((congrMul (pw_numeral 2 7).eqSymm (pw_pow two v (num 4))).eqTrans
      (pw_add two _ _).eqSymm)) (mul_le_mul_left (num 128) (pw_le_pw (num 4) cap))) (unit_monotone slow)
  have fcap : Γ ⊢[PRAAx] le (E*E) F := le_congr (.eqRefl _) ((pw_add two t t).eqSymm.eqTrans
    (congrAp2 powF (by ipra_ring) (.eqRefl two))) (Common.mul_le_mul ecap ecap)
  exact square_weight K a b E F (le_trans ha (le_of_lt left)) half
    (GaussianRationalHorner.positive_product _ _ (Common.one_le_succ _) (pw_one_le hq _)) fcap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSievePrecision
