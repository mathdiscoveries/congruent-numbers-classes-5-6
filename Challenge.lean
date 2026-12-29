/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
# Palomar Challenge: Congruent Numbers in Classes `5 (mod 8)` and `6 (mod 16)` on `(20M, 25M)`

Frozen specification matching the proved Lean 4 library `CongruentNumbers` verbatim
(`comparator.json`, 26 compared theorems):
* Unconditional kernel certification of all 1,406 small-slope integers of `S` (`small_set_certified`,
  `smallList_length`, `smallList_sorted`, `smallList_nodup`) and 8 explicit record witnesses
  (`t9a_record_witnesses_certified`).
* Classical structural equivalences and Fermat descent (`congruent_iff_elliptic_point`,
  `congruent_iff_three_squares_ap`, `two_torsion_classification`, `isCongruent_mul_sq_iff`,
  `not_isCongruent_one`, `not_isCongruent_two`).
* Soundness of the exact triangle certificate checker (`checkTriangleCert_sound`,
  `checkTriangleCert_elliptic`), root-number parity (`rootNumberSign_eq_neg_one_of_inT9aClass`),
  numerical error-margin threshold (`lprime_flag_threshold_sound`), and finite-set partition
  assembly (`t9a_finset_congruent_of_partition`, `t9a_congruent_of_inT9aClass_slope`).
* Pure-kernel real-inequality error-budget and rounding propagation for Lemmas 14 and 15
  (`higham_prod_error_bound`, `higham_seq_sum_error_bound`, `horner4_rounding_bound`,
  `lem_eone_propagation_under_48`, `lem_eone_tail_arg_bound`, `lem_eone_budget_le_eps`,
  `two_level_block_sum_error_bound`, `lem_round_propagation`, `lem_round_of_e1_bound`).
-/

@[expose] public section

namespace CongruentNumbers

/-! ### Core Definitions -/

/-- A natural number `n` is **congruent** if it is the area of a right triangle with
positive rational sides `(a, b, c)`. -/
def IsCongruent (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (n : ℚ)

/-- Affine equation of the congruent-number elliptic curve `E_n : y^2 = x^3 - n^2 x` over `ℚ`. -/
def OnCurve (n : ℕ) (x y : ℚ) : Prop :=
  y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

/-- `E_n` has a rational point not of order dividing `2` (i.e. with `y ≠ 0`). -/
def HasNonTwoTorsionPoint (n : ℕ) : Prop :=
  ∃ x y : ℚ, OnCurve n x y ∧ y ≠ 0

/-- `n` is the common difference of three positive rational squares in arithmetic progression:
`r^2, s^2, t^2` with `s^2 - r^2 = t^2 - s^2 = n`. -/
def IsThreeSquaresAP (n : ℕ) : Prop :=
  ∃ r s t : ℚ, 0 < r ∧ 0 < s ∧ 0 < t ∧ s ^ 2 - r ^ 2 = (n : ℚ) ∧ t ^ 2 - s ^ 2 = (n : ℚ)

/-- Target class `T` (also denoted `T9a`): squarefree `n` strictly between
`20,000,000` and `25,000,000` satisfying `n ≡ 5 (mod 8)` or `n ≡ 6 (mod 16)`. -/
def InT9aClass (n : ℕ) : Prop :=
  20000000 < n ∧ n < 25000000 ∧ Squarefree n ∧ (n % 8 = 5 ∨ n % 16 = 6)

/-- Exact rational right-triangle certificate `(pa/qa, pb/qb, pc/qc)`. -/
structure TriangleCert where
  pa : ℕ
  qa : ℕ
  pb : ℕ
  qb : ℕ
  pc : ℕ
  qc : ℕ

/-- Pure-integer decidable verifier for a rational right-triangle certificate of area `n`:
1. All six numerators and denominators are strictly positive.
2. Cleared-denominator Pythagoras: `(pa * qb * qc)^2 + (pb * qa * qc)^2 = (pc * qa * qb)^2`.
3. Cleared-denominator area: `pa * pb = 2 * n * qa * qb`. -/
def checkTriangleCert (n : ℕ) (cert : TriangleCert) : Bool :=
  decide (0 < cert.pa) &&
  decide (0 < cert.qa) &&
  decide (0 < cert.pb) &&
  decide (0 < cert.qb) &&
  decide (0 < cert.pc) &&
  decide (0 < cert.qc) &&
  ((cert.pa * cert.qb * cert.qc) ^ 2 + (cert.pb * cert.qa * cert.qc) ^ 2 ==
    (cert.pc * cert.qa * cert.qb) ^ 2) &&
  (cert.pa * cert.pb == 2 * n * cert.qa * cert.qb)

/-- Birch–Stephens global root number `w(E_n) ∈ {-1, 1}` for squarefree `n`:
`w(E_n) = -1` precisely when `n ≡ 5, 6, 7 (mod 8)`, and `+1` otherwise. -/
def rootNumberSign (n : ℕ) : ℤ :=
  if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then -1 else 1

/-- Explicit parameterized Gross–Zagier interface: for any `n ≥ 1`, if `L n = 0` and `L' n ≠ 0`,
then `E_n` has a rational point `(x, y)` with `y ≠ 0`. -/
def GZKHypothesis (L L' : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → L n = 0 → L' n ≠ 0 → HasNonTwoTorsionPoint n

/-- Explicit parameterized functional-equation vanishing interface: for squarefree `n` with
`rootNumberSign n = -1`, `L n = 0`. -/
def RootNumberVanishing (L : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, Squarefree n → rootNumberSign n = -1 → L n = 0

/-- Numerical analytic-slope certificate for `n`: `L n = 0` together with an approximate
derivative `L'_approx` and error bound `B ≥ 0` satisfying `|L' n - L'_approx| ≤ B` and
`4 * B < |L'_approx|`. -/
def AnalyticSlopeCert (L L' : ℕ → ℝ) (n : ℕ) : Prop :=
  L n = 0 ∧ ∃ L'_approx B : ℝ, 0 ≤ B ∧ |L' n - L'_approx| ≤ B ∧ 4 * B < |L'_approx|

/-- IEEE 754 binary64 unit roundoff `u = 2^{-53}`. -/
noncomputable def unitRoundoff : ℝ := 1 / (2 : ℝ) ^ 53

/-- Higham's rounding constant `γ_j(u) = j u / (1 - j u)`. -/
noncomputable def highamGamma (u : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * u / (1 - (j : ℝ) * u)

/-- Half-grid distance bound `D = 1/256 + 2^{-47}` for nearest-node rounding at spacing `1/128`. -/
noncomputable def e1HalfStep : ℝ := 1 / 256 + 1 / (2 : ℝ) ^ 47

/-- Target exponential-integral error budget `ε = 4 · 10^{-14}` (`E1_ABS` in `cn_l1.c`). -/
noncomputable def e1Eps : ℝ := ((4 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) ^ 14

/-- Exact degree-4 Taylor polynomial `∑_{j=0}^4 t_j d^j`. -/
def poly4 (t : Fin 5 → ℝ) (d : ℝ) : ℝ :=
  ∑ j : Fin 5, t j * d ^ (j : ℕ)

/-- Rounded degree-4 Horner evaluation of `t_0 + d (t_1 + d (t_2 + d (t_3 + d t_4)))`
with 8 elementary rounding perturbations `δ : Fin 8 → ℝ`. -/
def horner4Rounded (t : Fin 5 → ℝ) (d : ℝ) (δ : Fin 8 → ℝ) : ℝ :=
  let p3 := (t 3 + (t 4 * d) * (1 + δ 0)) * (1 + δ 1)
  let p2 := (t 2 + (p3 * d) * (1 + δ 2)) * (1 + δ 3)
  let p1 := (t 1 + (p2 * d) * (1 + δ 4)) * (1 + δ 5)
  (t 0 + (p1 * d) * (1 + δ 6)) * (1 + δ 7)

/-- Combined 7-component `E_1` error budget of Lemma 14 (`lem_eone` / `cn_e1_bound.py`),
parameterized by the grid-table bound `b_table`, the grid Horner scale `S_horner`, and the
truncation tail bound `b_tail` past `48 * (1 - 6 u)`. -/
noncomputable def e1SevenPartBudget (b_table S_horner b_tail : ℝ) : ℝ :=
  b_table +
  e1HalfStep ^ 5 / (5 * 120) +
  highamGamma unitRoundoff 8 * S_horner +
  (3 / (2 : ℝ) ^ 48 + (58 / 100 : ℝ) * unitRoundoff) +
  (highamGamma unitRoundoff 5 * (1 + highamGamma unitRoundoff 5) + unitRoundoff) +
  1 / (2 : ℝ) ^ 61 +
  b_tail

/-- Two-level block-summation rounding factor `ρ = γ_{β+1} (1 + γ_{1023}) + γ_{1023}`
for `1,024`-term binary64 inner blocks accumulated into `β + 1` outer sums. -/
noncomputable def roundRho (u : ℝ) (β : ℕ) : ℝ :=
  highamGamma u (β + 1) * (1 + highamGamma u 1023) + highamGamma u 1023

/-- Rounding-error upper bound `R#` of Lemma 15 (`lem_round` / `sharp.py`):
`2 ρ (1 + γ_3) (A* + ε W*) + 2 (ε (1 + γ_3) W* + γ_3 A*) + (10^{-16} + u (1 + 10^{-16})) |l1|`. -/
noncomputable def roundBound (u ε W_star A_star l1 : ℝ) (β : ℕ) : ℝ :=
  2 * roundRho u β * (1 + highamGamma u 3) * (A_star + ε * W_star) +
  2 * (ε * (1 + highamGamma u 3) * W_star + highamGamma u 3 * A_star) +
  (1 / ((10 : ℕ) : ℝ) ^ 16 + u * (1 + 1 / ((10 : ℕ) : ℝ) ^ 16)) * |l1|

/-- The 1406 numbers of `S`, in `small.txt` order. -/
def smallList : List ℕ :=
  [ 20002710, 20004886, 20005685, 20007645, 20014694, 20032149, 20032998, 20035645, 20037693, 20039558,
    20042278, 20048790, 20058997, 20060029, 20060365, 20061910, 20067205, 20067622, 20071254, 20071669,
    20074054, 20074285, 20075685, 20076582, 20078845, 20081814, 20085005, 20097469, 20098118, 20108485,
    20115318, 20118070, 20127334, 20128197, 20131014, 20134902, 20141142, 20144278, 20149030, 20151445,
    20155389, 20160957, 20168269, 20170070, 20171829, 20176310, 20176982, 20179141, 20199622, 20200749,
    20203302, 20205430, 20206181, 20206886, 20212797, 20219989, 20219990, 20221405, 20225581, 20231989,
    20235446, 20235701, 20239926, 20246989, 20251909, 20253309, 20257205, 20263045, 20267485, 20267574,
    20279141, 20279270, 20283013, 20283222, 20290485, 20292118, 20293741, 20296326, 20300694, 20305973,
    20316405, 20323334, 20323565, 20324829, 20326326, 20326917, 20331101, 20331381, 20336205, 20337990,
    20338309, 20339990, 20341365, 20343414, 20344470, 20345430, 20345622, 20345853, 20346645, 20363741,
    20364973, 20365926, 20367581, 20374189, 20374998, 20377526, 20377878, 20378454, 20378886, 20381334,
    20381686, 20386717, 20387581, 20388381, 20393661, 20393821, 20400486, 20402085, 20404293, 20407830,
    20419341, 20419654, 20426294, 20431014, 20431110, 20438102, 20438893, 20441317, 20447526, 20448822,
    20450390, 20452861, 20461062, 20462629, 20463798, 20469574, 20478333, 20478349, 20480070, 20481749,
    20486765, 20488630, 20492885, 20493510, 20493910, 20495365, 20497861, 20499782, 20502246, 20517645,
    20521798, 20524853, 20527606, 20535509, 20539621, 20546173, 20550805, 20551574, 20553997, 20554581,
    20558406, 20561254, 20568054, 20568341, 20570662, 20571005, 20572502, 20579078, 20580438, 20583901,
    20584758, 20598765, 20600054, 20611173, 20616006, 20618645, 20620086, 20630749, 20632405, 20634805,
    20642182, 20651654, 20651757, 20658181, 20678630, 20679565, 20683141, 20683509, 20684230, 20689958,
    20691285, 20694597, 20696981, 20698054, 20698581, 20700237, 20700534, 20703174, 20705286, 20706790,
    20711126, 20715045, 20715781, 20716213, 20719974, 20721781, 20723701, 20727141, 20732749, 20735814,
    20738029, 20739014, 20746005, 20747622, 20747701, 20749061, 20757397, 20757629, 20759414, 20760486,
    20765381, 20772934, 20776470, 20783398, 20783878, 20790854, 20804797, 20805189, 20807645, 20810909,
    20813357, 20814086, 20814198, 20815270, 20822662, 20823510, 20823654, 20829309, 20832342, 20833670,
    20835222, 20837341, 20838045, 20839126, 20840118, 20840645, 20845869, 20853645, 20857670, 20863254,
    20868213, 20870189, 20882774, 20894941, 20906845, 20908182, 20915494, 20925894, 20926101, 20930774,
    20931046, 20931334, 20941845, 20942605, 20950454, 20951990, 20953981, 20955701, 20958566, 20958774,
    20959878, 20961805, 20963077, 20967494, 20969894, 20970566, 20975245, 20976870, 20978165, 20978342,
    20978886, 20979309, 20979910, 20980230, 20980518, 20983389, 20985382, 20993510, 20994501, 20995397,
    21010605, 21013926, 21014182, 21015309, 21015878, 21018613, 21020070, 21021526, 21025430, 21061302,
    21064134, 21067421, 21069341, 21069605, 21071670, 21073030, 21082709, 21087462, 21087606, 21088309,
    21089990, 21092245, 21095286, 21097654, 21099021, 21101990, 21108061, 21114646, 21121061, 21123622,
    21124438, 21128821, 21131133, 21132085, 21134005, 21134405, 21137885, 21138278, 21141669, 21143974,
    21147830, 21149926, 21152406, 21153958, 21154029, 21155965, 21156486, 21156861, 21159526, 21160678,
    21170669, 21174582, 21179381, 21179910, 21185718, 21186717, 21188838, 21190566, 21191149, 21191469,
    21204518, 21205014, 21206157, 21209446, 21209893, 21210310, 21213629, 21214630, 21215766, 21220285,
    21222461, 21228461, 21232749, 21235462, 21237437, 21238301, 21240061, 21241693, 21246901, 21249366,
    21257270, 21260741, 21271709, 21277165, 21284733, 21289989, 21290821, 21291445, 21300726, 21300774,
    21301782, 21303013, 21304614, 21310918, 21317430, 21319805, 21322806, 21328021, 21333205, 21339229,
    21339285, 21341541, 21345846, 21350901, 21354565, 21356885, 21357269, 21361894, 21371581, 21374934,
    21377094, 21377885, 21380390, 21381366, 21383094, 21385581, 21386085, 21400022, 21402285, 21402870,
    21403965, 21410405, 21424182, 21425030, 21432053, 21436454, 21442029, 21447381, 21450685, 21450806,
    21456246, 21460054, 21461109, 21478205, 21478726, 21482934, 21484374, 21484918, 21486966, 21489733,
    21494965, 21495846, 21496237, 21498573, 21499606, 21509286, 21510678, 21514317, 21521157, 21522773,
    21523677, 21534173, 21535813, 21539958, 21548189, 21554886, 21558173, 21562086, 21562341, 21565894,
    21571021, 21576173, 21577605, 21578341, 21581285, 21585270, 21587253, 21590645, 21602605, 21605430,
    21608949, 21616374, 21618070, 21621365, 21621477, 21622438, 21623046, 21623334, 21629389, 21629606,
    21649461, 21650982, 21652141, 21652205, 21654101, 21662454, 21666614, 21675765, 21675990, 21678230,
    21678485, 21678709, 21683798, 21685613, 21687574, 21693782, 21713741, 21717381, 21720101, 21722709,
    21723373, 21727574, 21727789, 21732630, 21734630, 21737670, 21741909, 21743590, 21744061, 21745670,
    21747989, 21750582, 21751702, 21752790, 21755485, 21755909, 21759718, 21763686, 21766029, 21767830,
    21775142, 21780374, 21789373, 21789734, 21795389, 21799734, 21812694, 21813389, 21816165, 21816229,
    21821254, 21822326, 21825597, 21827397, 21840429, 21841685, 21843062, 21845445, 21853381, 21861894,
    21872726, 21874445, 21879781, 21886662, 21888886, 21892934, 21900214, 21901766, 21904246, 21905821,
    21910421, 21913286, 21914365, 21915654, 21918805, 21919445, 21925189, 21927989, 21928214, 21928829,
    21932365, 21937389, 21939782, 21941366, 21944486, 21945605, 21946301, 21948134, 21948646, 21951821,
    21954405, 21962198, 21966245, 21966485, 21976773, 21979830, 21982549, 21984461, 21995638, 22003014,
    22004877, 22016870, 22022141, 22023670, 22025101, 22025414, 22034630, 22037845, 22038245, 22038421,
    22040310, 22042326, 22044781, 22051606, 22055574, 22057053, 22059845, 22061261, 22067110, 22069261,
    22072341, 22072965, 22074262, 22076205, 22077046, 22082461, 22094005, 22095597, 22097237, 22101829,
    22104182, 22128774, 22134022, 22134581, 22136989, 22140085, 22143877, 22145718, 22150949, 22153261,
    22158934, 22170742, 22177446, 22182461, 22184502, 22185429, 22191526, 22193845, 22199430, 22202374,
    22204405, 22207430, 22208109, 22221101, 22223757, 22223845, 22227302, 22243461, 22247894, 22248038,
    22255445, 22255565, 22257165, 22257494, 22258941, 22259014, 22259269, 22259334, 22259814, 22266861,
    22272006, 22279541, 22280630, 22283734, 22284309, 22293670, 22296469, 22296614, 22301430, 22302390,
    22302741, 22302781, 22306822, 22308781, 22309957, 22317365, 22318285, 22318805, 22320726, 22321405,
    22326774, 22330205, 22330445, 22332310, 22333189, 22341581, 22342397, 22343189, 22347509, 22349238,
    22350374, 22350629, 22357830, 22369501, 22382310, 22385686, 22390309, 22396957, 22397334, 22397837,
    22399557, 22403789, 22404517, 22405133, 22409589, 22416694, 22420470, 22426445, 22431029, 22437701,
    22441622, 22446790, 22447158, 22451590, 22458134, 22460757, 22466885, 22480757, 22482085, 22484869,
    22486774, 22488422, 22489973, 22490886, 22495741, 22498229, 22501013, 22510509, 22511181, 22511429,
    22512469, 22526998, 22529845, 22533846, 22538390, 22539910, 22542221, 22542245, 22545174, 22548845,
    22555526, 22559357, 22562918, 22572685, 22572934, 22573654, 22573894, 22574245, 22574805, 22575397,
    22576790, 22578454, 22581510, 22582806, 22585894, 22587685, 22593085, 22596134, 22596998, 22597333,
    22601301, 22601821, 22602486, 22603189, 22604838, 22605733, 22606086, 22610118, 22610742, 22615045,
    22616022, 22619030, 22619917, 22623622, 22624726, 22632166, 22641229, 22648805, 22650285, 22651654,
    22654149, 22654166, 22659005, 22673766, 22674845, 22674949, 22682005, 22683661, 22686854, 22689485,
    22692246, 22696061, 22697285, 22698726, 22703398, 22704374, 22708101, 22709302, 22710701, 22710966,
    22716805, 22719669, 22721197, 22728693, 22729894, 22735398, 22737869, 22742005, 22744214, 22749389,
    22757421, 22763285, 22770854, 22772373, 22776294, 22785189, 22785605, 22786070, 22790454, 22794909,
    22799029, 22800966, 22803285, 22818829, 22819542, 22820477, 22820838, 22823686, 22831446, 22832054,
    22832869, 22836509, 22837485, 22838790, 22842645, 22844213, 22851462, 22855461, 22858198, 22864470,
    22868885, 22869021, 22869645, 22876598, 22879429, 22883005, 22884854, 22885445, 22893117, 22898829,
    22909245, 22916901, 22918661, 22921478, 22922214, 22930685, 22936349, 22940749, 22942086, 22945461,
    22948710, 22949405, 22958429, 22965781, 22966806, 22969734, 22972406, 22985526, 22997846, 23011373,
    23012005, 23014245, 23018838, 23020662, 23024573, 23025334, 23026614, 23033301, 23034085, 23039301,
    23045638, 23046230, 23048165, 23054581, 23054790, 23059285, 23062245, 23074278, 23076973, 23077437,
    23079414, 23084605, 23085366, 23087045, 23097349, 23106774, 23109814, 23110934, 23116413, 23118405,
    23124454, 23127622, 23128165, 23128710, 23133957, 23138485, 23142405, 23143885, 23154469, 23157277,
    23162518, 23171109, 23171629, 23171973, 23185830, 23188758, 23198278, 23198326, 23204757, 23213190,
    23229030, 23238677, 23245926, 23248582, 23248893, 23249605, 23250381, 23251558, 23253005, 23253069,
    23260406, 23262205, 23262902, 23266285, 23267766, 23273430, 23274438, 23277782, 23279469, 23287110,
    23287654, 23289846, 23290486, 23291509, 23295462, 23304982, 23309533, 23311765, 23312294, 23314870,
    23327494, 23338445, 23338461, 23340949, 23342262, 23347830, 23357501, 23359781, 23362086, 23363085,
    23364582, 23369430, 23372349, 23374310, 23383126, 23383238, 23389814, 23389901, 23390213, 23392477,
    23394326, 23398837, 23399717, 23401734, 23403261, 23406893, 23408853, 23410389, 23416653, 23420405,
    23426005, 23427253, 23427670, 23430381, 23432726, 23432790, 23437445, 23440965, 23442198, 23442918,
    23449029, 23449309, 23457494, 23458413, 23461085, 23477597, 23484021, 23485910, 23488509, 23489206,
    23490022, 23490870, 23502245, 23505734, 23513469, 23514621, 23519749, 23520965, 23523285, 23526005,
    23526246, 23527158, 23529005, 23529558, 23533174, 23533645, 23536685, 23538829, 23539222, 23547846,
    23551869, 23555829, 23561949, 23568630, 23577437, 23582886, 23586710, 23587733, 23588021, 23590870,
    23600454, 23601814, 23607430, 23615405, 23620790, 23621565, 23621910, 23625462, 23626741, 23627526,
    23629229, 23629565, 23630757, 23633765, 23634710, 23634726, 23641654, 23643613, 23645766, 23645869,
    23662262, 23666389, 23669542, 23670390, 23671718, 23673917, 23674501, 23674885, 23683974, 23685365,
    23685766, 23692710, 23698893, 23701213, 23705157, 23708045, 23711709, 23717397, 23719301, 23719805,
    23721245, 23726454, 23727301, 23727709, 23738421, 23742374, 23749429, 23749494, 23752885, 23755974,
    23759749, 23760854, 23761549, 23764565, 23772838, 23783318, 23783405, 23783430, 23789837, 23789878,
    23793109, 23797909, 23799245, 23804477, 23806613, 23807014, 23808837, 23815181, 23815605, 23818470,
    23819941, 23825029, 23827197, 23829990, 23831142, 23832021, 23834085, 23839574, 23842221, 23846694,
    23851245, 23855645, 23864885, 23867974, 23873270, 23879526, 23885221, 23891446, 23906054, 23907117,
    23908885, 23912102, 23913285, 23914733, 23916454, 23926957, 23927429, 23927574, 23929269, 23937078,
    23942101, 23944741, 23947765, 23949165, 23949453, 23951654, 23952061, 23953629, 23953685, 23953974,
    23956118, 23957670, 23963789, 23964349, 23967526, 23978006, 23987238, 23991069, 24002022, 24004662,
    24008685, 24008757, 24010005, 24012406, 24013286, 24014117, 24023174, 24023669, 24025029, 24025165,
    24028405, 24039078, 24044709, 24055045, 24058054, 24058205, 24058549, 24059046, 24060134, 24064854,
    24077958, 24086357, 24094037, 24096053, 24096557, 24101974, 24103293, 24105205, 24106054, 24110421,
    24111165, 24120949, 24121885, 24129014, 24131622, 24155149, 24158998, 24159261, 24166982, 24169670,
    24175333, 24177117, 24179253, 24181718, 24183789, 24188565, 24192173, 24196885, 24197069, 24205981,
    24212181, 24212573, 24214845, 24218006, 24219670, 24220294, 24227302, 24227798, 24228022, 24236989,
    24240957, 24261126, 24262581, 24264933, 24267254, 24267389, 24268454, 24273845, 24276085, 24284006,
    24286966, 24292981, 24294005, 24297942, 24298269, 24304182, 24311606, 24313709, 24313910, 24316365,
    24317174, 24318021, 24322214, 24331573, 24336213, 24336701, 24336741, 24345629, 24346374, 24346749,
    24352534, 24366534, 24369286, 24376805, 24377669, 24378589, 24379485, 24383021, 24384885, 24395782,
    24397069, 24397926, 24398358, 24405990, 24416566, 24416758, 24416806, 24424070, 24424646, 24424869,
    24426069, 24429405, 24429741, 24429990, 24433805, 24436861, 24441341, 24445805, 24449269, 24455046,
    24458221, 24458662, 24464581, 24466461, 24466710, 24475445, 24480885, 24481462, 24483270, 24485461,
    24486717, 24487141, 24489941, 24494982, 24505629, 24508589, 24508790, 24512109, 24519030, 24534213,
    24539853, 24541069, 24542278, 24546822, 24549389, 24549510, 24551366, 24552582, 24555062, 24557781,
    24559894, 24563190, 24572310, 24574214, 24578709, 24580149, 24592557, 24593101, 24593205, 24600422,
    24611509, 24611685, 24614934, 24616221, 24616605, 24618406, 24618854, 24619309, 24620758, 24627590,
    24627965, 24628294, 24632837, 24640134, 24641078, 24648486, 24648790, 24661622, 24663606, 24668534,
    24668646, 24674934, 24674989, 24677405, 24677846, 24680454, 24682885, 24685206, 24686517, 24692045,
    24692629, 24695981, 24696917, 24697990, 24698310, 24702421, 24702470, 24718405, 24719645, 24722085,
    24722565, 24726061, 24727046, 24738861, 24744390, 24766997, 24767078, 24768502, 24772629, 24773853,
    24781109, 24781414, 24788909, 24792870, 24797910, 24798741, 24802997, 24807094, 24808245, 24811670,
    24811942, 24812853, 24814966, 24816630, 24818006, 24818365, 24818405, 24820230, 24821693, 24831254,
    24831773, 24833653, 24833766, 24845509, 24847782, 24852821, 24854109, 24857814, 24859005, 24861805,
    24868470, 24868573, 24876374, 24880710, 24880981, 24884965, 24886981, 24887581, 24887654, 24887829,
    24894005, 24898870, 24909126, 24919085, 24922294, 24923437, 24933365, 24941414, 24942822, 24944245,
    24946381, 24948070, 24955926, 24961494, 24963245, 24967974, 24969990, 24970301, 24970405, 24973446,
    24976502, 24980405, 24982774, 24990454, 24991621, 24997749 ]

/-! ### Compared Theorems -/

/-- **Kernel certificate for all of `S`**: every number of `S` is in `T`, is congruent, and
has a rational point `(x, y)` with `y ≠ 0` on `E_n : y^2 = x^3 - n^2 x`. -/
theorem small_set_certified :
    ∀ n ∈ smallList, InT9aClass n ∧ IsCongruent n ∧ HasNonTwoTorsionPoint n := by sorry

/-- `S` has 1,406 numbers. -/
theorem smallList_length : smallList.length = 1406 := by sorry

/-- `smallList` is strictly increasing. -/
theorem smallList_sorted : smallList.Pairwise (· < ·) := by sorry

/-- `smallList` has no duplicates. -/
theorem smallList_nodup : smallList.Nodup := by sorry

/-- **Elliptic-curve existence equivalence**: for `n ≥ 1`, `n` is congruent if and only if
`E_n : y^2 = x^3 - n^2 x` has a rational point `(x, y)` with `y ≠ 0`. -/
theorem congruent_iff_elliptic_point {n : ℕ} (hn : 1 ≤ n) :
    IsCongruent n ↔ HasNonTwoTorsionPoint n := by sorry

/-- **Three squares in arithmetic progression**: for `n ≥ 1`, `n` is congruent if and only if
`n` is the common difference of three positive rational squares in arithmetic progression. -/
theorem congruent_iff_three_squares_ap {n : ℕ} (hn : 1 ≤ n) :
    IsCongruent n ↔ IsThreeSquaresAP n := by sorry

/-- **Affine 2-torsion classification on `E_n`**: an affine rational point `(x, y)` on
`y^2 = x^3 - n^2 x` has `y = 0` if and only if `x ∈ {0, n, -n}`. -/
theorem two_torsion_classification {n : ℕ} (_hn : 1 ≤ n) (x y : ℚ) (h : OnCurve n x y) :
    y = 0 ↔ x = 0 ∨ x = (n : ℚ) ∨ x = -(n : ℚ) := by sorry

/-- **Square-factor invariance**: multiplying `n` by any positive square `k^2` preserves
congruence (`IsCongruent (n * k^2) ↔ IsCongruent n`). -/
theorem isCongruent_mul_sq_iff (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsCongruent (n * k ^ 2) ↔ IsCongruent n := by sorry

/-- **Fermat's right-triangle theorem**: `1` is not a congruent number. -/
theorem not_isCongruent_one : ¬ IsCongruent 1 := by sorry

/-- **`2` is not a congruent number**. -/
theorem not_isCongruent_two : ¬ IsCongruent 2 := by sorry

/-- Every `n ∈ InT9aClass` has mod-8 residue sign `rootNumberSign n = -1` (identifying this
explicitly defined residue-sign function with the Birch–Stephens elliptic-curve global root
number `w(E_n)` is external literature outside Lean, as documented in `BARRIERS.md`). -/
theorem rootNumberSign_eq_neg_one_of_inT9aClass {n : ℕ} (h : InT9aClass n) :
    rootNumberSign n = -1 := by sorry

/-- **Error-margin soundness**: if `0 ≤ B`, `|L'_true - L'_approx| ≤ B`, and
`4 * B < |L'_approx|`, then `L'_true ≠ 0` and `3 * B < |L'_true|`. -/
theorem lprime_flag_threshold_sound {L'_true L'_approx B : ℝ}
    (hB : 0 ≤ B)
    (herr : |L'_true - L'_approx| ≤ B)
    (hgap : 4 * B < |L'_approx|) :
    L'_true ≠ 0 ∧ 3 * B < |L'_true| := by sorry

/-- **Finite-set partition assembly**: for any finite set `S : Finset ℕ` of positive integers
covered by `S_nonzero ∪ S_small`, if every `n ∈ S_nonzero` has an `AnalyticSlopeCert L L' n`
and every `n ∈ S_small` passes `checkTriangleCert`, then given `GZKHypothesis L L'`, every
`n ∈ S` satisfies `IsCongruent n ∧ HasNonTwoTorsionPoint n`. -/
theorem t9a_finset_congruent_of_partition {L L' : ℕ → ℝ} {S S_nonzero S_small : Finset ℕ}
    (hpos : ∀ n ∈ S, 1 ≤ n)
    (hpart : S ⊆ S_nonzero ∪ S_small)
    (hGZK : GZKHypothesis L L')
    (h_nz : ∀ n ∈ S_nonzero, AnalyticSlopeCert L L' n)
    (h_sm : ∀ n ∈ S_small, ∃ cert : TriangleCert, checkTriangleCert n cert = true) :
    ∀ n ∈ S, IsCongruent n ∧ HasNonTwoTorsionPoint n := by sorry

/-- **InT9aClass analytic-slope bridge**: for any `n ∈ InT9aClass`, combining
`rootNumberSign n = -1`, `RootNumberVanishing L`, an error-bounded slope `|L'_approx| > 4 B`,
and `GZKHypothesis L L'` proves `IsCongruent n ∧ HasNonTwoTorsionPoint n`. -/
theorem t9a_congruent_of_inT9aClass_slope {L L' : ℕ → ℝ} {n : ℕ}
    (ht9a : InT9aClass n)
    (hVanish : RootNumberVanishing L)
    (hGZK : GZKHypothesis L L')
    {L'_approx B : ℝ}
    (hB : 0 ≤ B)
    (herr : |L' n - L'_approx| ≤ B)
    (hgap : 4 * B < |L'_approx|) :
    IsCongruent n ∧ HasNonTwoTorsionPoint n := by sorry

/-- **Soundness of `checkTriangleCert`**: every accepted certificate proves `IsCongruent n`. -/
theorem checkTriangleCert_sound {n : ℕ} {cert : TriangleCert}
    (h : checkTriangleCert n cert = true) : IsCongruent n := by sorry

/-- **Elliptic-curve soundness of `checkTriangleCert`**: every accepted certificate proves
`HasNonTwoTorsionPoint n`. -/
theorem checkTriangleCert_elliptic {n : ℕ} {cert : TriangleCert}
    (h : checkTriangleCert n cert = true) : HasNonTwoTorsionPoint n := by sorry

/-- **Direct pure-kernel Pratt and triangle certification of all 8 record witnesses** (independent
of the external numerical slope computation; `20,002,710`, `20,450,390`,
`20,863,254`, `20,300,694`, `20,723,701`, `21,209,893`, `22,330,205`, `24,424,646`). -/
theorem t9a_record_witnesses_certified :
    ∀ n ∈ [20002710, 20450390, 20863254, 20300694, 20723701, 21209893, 22330205, 24424646],
      InT9aClass n ∧ IsCongruent n ∧ HasNonTwoTorsionPoint n := by sorry

/-- **Higham's product rounding bound**: for `j` elementary relative roundings `|δ_i| ≤ u`
with `0 ≤ u` and `j u < 1`, `|∏_{i < j} (1 + δ_i) - 1| ≤ γ_j(u)`. -/
theorem higham_prod_error_bound {j : ℕ} {u : ℝ} {δ : ℕ → ℝ}
    (hu : 0 ≤ u) (hju : (j : ℝ) * u < 1)
    (hδ : ∀ i ∈ Finset.range j, |δ i| ≤ u) :
    |∏ i ∈ Finset.range j, (1 + δ i) - 1| ≤ highamGamma u j := by sorry

/-- **Higham sequential summation bound**: for `0 ≤ u` with `n u < 1`, if `s 1 = x 0` and each
subsequent addition `i ∈ {1, …, n}` incurs relative error at most `u`
(`|s (i + 1) - (s i + x i)| ≤ u |s i + x i|`), then
`|s (n + 1) - ∑_{i=0}^n x_i| ≤ γ_n(u) ∑_{i=0}^n |x_i|`. -/
theorem higham_seq_sum_error_bound {n : ℕ} {u : ℝ} {x s : ℕ → ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hs1 : s 1 = x 0)
    (hstep : ∀ i, 1 ≤ i → i ≤ n → |s (i + 1) - (s i + x i)| ≤ u * |s i + x i|) :
    |s (n + 1) - ∑ i ∈ Finset.range (n + 1), x i| ≤
      highamGamma u n * ∑ i ∈ Finset.range (n + 1), |x i| := by sorry

/-- **Degree-4 Horner rounding bound**: evaluating `t_0 + d(t_1 + d(t_2 + d(t_3 + d t_4)))`
with 8 elementary roundings `|δ_i| ≤ u` (`0 ≤ u`, `8 u < 1`) incurs error at most
`γ_8(u) ∑_{j=0}^4 |t_j| |d|^j`. -/
theorem horner4_rounding_bound {u d : ℝ} {t : Fin 5 → ℝ} {δ : Fin 8 → ℝ}
    (hu : 0 ≤ u) (h8u : 8 * u < 1)
    (hδ : ∀ i : Fin 8, |δ i| ≤ u) :
    |horner4Rounded t d δ - poly4 t d| ≤
      highamGamma u 8 * ∑ j : Fin 5, |t j| * |d| ^ (j : ℕ) := by sorry

/-- **Lemma 14 (`lem_eone`) error propagation for the evaluation branch (`x_hat < 48`)**:
combining 5-rounding argument error (`x_hat = x_ex ∏_{i<5}(1 + δx_i)` with `|x E_1'(x)| ≤ 1`),
table coefficient error, degree-4 Taylor remainder (`D^5 / (5 * 5!)`), 8-rounding Horner error,
logarithm/addition rounding (`|log c|, log k < 32`, 1-ulp `log`), `dx` rounding (`≤ 2^{-61}`),
and `log(fl(c k))` vs `log c + log k` yields `|v - E_1(x_ex)| ≤ e1SevenPartBudget`. -/
theorem lem_eone_propagation_under_48
    {x_ex x_hat x_g dx_hat : ℝ}
    {δx : ℕ → ℝ} {t c_tay : Fin 5 → ℝ} {δh : Fin 8 → ℝ}
    {b_table S_horner b_tail : ℝ}
    {Ein_eval Ein_xhat E1_xhat E1_xex : ℝ}
    {gamma_ex gamma_hat log_c_hat log_k log_xhat fl_log_c fl_log_k g0 L_hat : ℝ}
    (hx_ex : 0 < x_ex)
    (hx_hat : x_hat = x_ex * ∏ i ∈ Finset.range 5, (1 + δx i))
    (hδx : ∀ i ∈ Finset.range 5, |δx i| ≤ unitRoundoff)
    (hdx_abs : |dx_hat| ≤ e1HalfStep)
    (hdx_err : |dx_hat - (x_hat - x_g)| ≤ 1 / (2 : ℝ) ^ 61)
    (hδh : ∀ i : Fin 8, |δh i| ≤ unitRoundoff)
    (htab : ∑ j : Fin 5, |t j - c_tay j| * e1HalfStep ^ (j : ℕ) ≤ b_table)
    (hscale : ∑ j : Fin 5, |t j| * e1HalfStep ^ (j : ℕ) ≤ S_horner)
    (hbtail : 0 ≤ b_tail)
    (hE1_def : E1_xhat = Ein_xhat - (gamma_ex + log_xhat))
    (htaylor : |poly4 c_tay dx_hat - Ein_eval| ≤ |dx_hat| ^ 5 / (5 * 120))
    (hEin_lip : |Ein_eval - Ein_xhat| ≤ |dx_hat - (x_hat - x_g)|)
    (hE1_lip : |E1_xhat - E1_xex| ≤ |x_hat - x_ex| / min x_ex x_hat)
    (hlog_split : |log_xhat - (log_c_hat + log_k)| ≤ unitRoundoff)
    (hlog_c : |fl_log_c - log_c_hat| ≤ 1 / (2 : ℝ) ^ 48)
    (hgamma : |gamma_hat - gamma_ex| ≤ (58 / 100 : ℝ) * unitRoundoff)
    (hg0 : |g0 - (gamma_hat + fl_log_c)| ≤ 1 / (2 : ℝ) ^ 49)
    (hlog_k : |fl_log_k - log_k| ≤ 1 / (2 : ℝ) ^ 48)
    (hLhat : |L_hat - (g0 + fl_log_k)| ≤ 1 / (2 : ℝ) ^ 49) :
    |(horner4Rounded t dx_hat δh - L_hat) - E1_xex| ≤
      e1SevenPartBudget b_table S_horner b_tail := by sorry

/-- **Lemma 14 (`lem_eone`) truncation-branch argument bound**: if the 5-rounding binary64
argument `x_hat = x_ex ∏_{i<5}(1 + δx_i)` satisfies `48 ≤ x_hat`, then the exact argument
satisfies `48 * (1 - 6 u) ≤ x_ex` and `47.99 < x_ex`. -/
theorem lem_eone_tail_arg_bound {x_ex x_hat : ℝ} {δx : ℕ → ℝ}
    (hx_ex : 0 < x_ex)
    (hx_hat : x_hat = x_ex * ∏ i ∈ Finset.range 5, (1 + δx i))
    (hδx : ∀ i ∈ Finset.range 5, |δx i| ≤ unitRoundoff)
    (h48 : 48 ≤ x_hat) :
    48 * (1 - 6 * unitRoundoff) ≤ x_ex ∧ (4799 / 100 : ℝ) < x_ex := by sorry

/-- **Lemma 14 (`lem_eone`) `grid-fma.tsv` budget verification**: under the grid bounds
`b_table ≤ 1.076e-15`, `S_horner ≤ 4.4485`, and `b_tail ≤ 3e-23`, the 7-component error budget
satisfies `e1SevenPartBudget ≤ 1.794e-14 ≤ 4e-14 = e1Eps`. -/
theorem lem_eone_budget_le_eps {b_table S_horner b_tail : ℝ}
    (htab : b_table ≤ 1076 / (10 : ℝ) ^ 18)
    (hscale : S_horner ≤ 44485 / 10000)
    (htail : b_tail ≤ 3 / (10 : ℝ) ^ 23) :
    e1SevenPartBudget b_table S_horner b_tail ≤ 1794 / (10 : ℝ) ^ 17 ∧
      e1SevenPartBudget b_table S_horner b_tail ≤ e1Eps := by sorry

/-- **Two-level block summation absolute error bound** (Lemma 15): combining inner block
absolute errors `|S_blk b - E_blk b| ≤ γ_in * M_blk b` (where `|E_blk b| ≤ M_blk b`) with
outer accumulation error `|S - ∑ S_blk b| ≤ γ_out * ∑ |S_blk b|` (`0 ≤ γ_out`) yields
`|S - ∑ E_blk b| ≤ (γ_out (1 + γ_in) + γ_in) * ∑ M_blk b`. -/
theorem two_level_block_sum_error_bound {B : Finset ℕ}
    {E_blk M_blk S_blk : ℕ → ℝ} {S γ_in γ_out : ℝ}
    (hγ_out : 0 ≤ γ_out)
    (hEM : ∀ b ∈ B, |E_blk b| ≤ M_blk b)
    (hinner : ∀ b ∈ B, |S_blk b - E_blk b| ≤ γ_in * M_blk b)
    (houter : |S - ∑ b ∈ B, S_blk b| ≤ γ_out * ∑ b ∈ B, |S_blk b|) :
    |S - ∑ b ∈ B, E_blk b| ≤ (γ_out * (1 + γ_in) + γ_in) * ∑ b ∈ B, M_blk b := by sorry

/-- **Lemma 15 (`lem_round`) rounding-error propagation**: combining per-term `E_1` bounds
`|v_k - E_k| ≤ ε`, 3-rounding perturbations `|θ_k| ≤ γ_3(u)`, exact weight/weighted-sum bounds
`∑ |w_k| ≤ W*` and `∑ |w_k| E_k ≤ A*`, two-level block-summation error
`|S - ∑ t_k| ≤ ρ ∑ |t_k|`, binary64 cast error `|d - 2 S| ≤ u |d|`, and 17-digit formatting
error `|l1 - d| ≤ 10^{-16} |l1|` proves `|l1 - 2 ∑_{k ∈ I} χ_k w_k E_k| ≤ roundBound`. -/
theorem lem_round_propagation {I : Finset ℕ} {β : ℕ}
    {u ε W_star A_star S d l1 : ℝ}
    {χ w E v θ t : ℕ → ℝ}
    (hu : 0 ≤ u)
    (h1023 : (1023 : ℝ) * u < 1)
    (hβ : ((β + 1 : ℕ) : ℝ) * u < 1)
    (hε : 0 ≤ ε)
    (hχ : ∀ k ∈ I, |χ k| ≤ 1)
    (hE : ∀ k ∈ I, 0 ≤ E k)
    (hW : ∑ k ∈ I, |w k| ≤ W_star)
    (hA : ∑ k ∈ I, |w k| * E k ≤ A_star)
    (hv : ∀ k ∈ I, |v k - E k| ≤ ε)
    (hθ : ∀ k ∈ I, |θ k| ≤ highamGamma u 3)
    (ht : ∀ k ∈ I, t k = χ k * w k * v k * (1 + θ k))
    (hS : |S - ∑ k ∈ I, t k| ≤ roundRho u β * ∑ k ∈ I, |t k|)
    (hcast : |d - 2 * S| ≤ u * |d|)
    (hprint : |l1 - d| ≤ (1 / (10 : ℝ) ^ 16) * |l1|) :
    |l1 - 2 * ∑ k ∈ I, χ k * w k * E k| ≤ roundBound u ε W_star A_star l1 β := by sorry

/-- **Lemma 15 (`lem_round`) end-to-end specialization from `0 ≤ E_k ≤ E_max` and 3 elementary
per-term roundings**: discharges `A* = E_max * W*` (matching `A* = (μ + e^{-1}) W*`) and
`|θ_k| ≤ γ_3(u)` via `higham_prod_error_bound`, concluding
`|l1 - 2 ∑_{k ∈ I} χ_k w_k E_k| ≤ roundBound u ε W_star (E_max * W_star) l1 β`. -/
theorem lem_round_of_e1_bound {I : Finset ℕ} {β : ℕ}
    {u ε W_star E_max S d l1 : ℝ}
    {χ w E v t : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
    (hu : 0 ≤ u)
    (h1023 : (1023 : ℝ) * u < 1)
    (hβ : ((β + 1 : ℕ) : ℝ) * u < 1)
    (hε : 0 ≤ ε)
    (hEmax : 0 ≤ E_max)
    (hχ : ∀ k ∈ I, |χ k| ≤ 1)
    (hE : ∀ k ∈ I, 0 ≤ E k ∧ E k ≤ E_max)
    (hW : ∑ k ∈ I, |w k| ≤ W_star)
    (hv : ∀ k ∈ I, |v k - E k| ≤ ε)
    (hδ : ∀ k ∈ I, ∀ i ∈ Finset.range 3, |δ k i| ≤ u)
    (ht : ∀ k ∈ I, t k = χ k * w k * v k * ∏ i ∈ Finset.range 3, (1 + δ k i))
    (hS : |S - ∑ k ∈ I, t k| ≤ roundRho u β * ∑ k ∈ I, |t k|)
    (hcast : |d - 2 * S| ≤ u * |d|)
    (hprint : |l1 - d| ≤ (1 / (10 : ℝ) ^ 16) * |l1|) :
    |l1 - 2 * ∑ k ∈ I, χ k * w k * E k| ≤ roundBound u ε W_star (E_max * W_star) l1 β := by sorry

end CongruentNumbers
