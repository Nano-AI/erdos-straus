import ErdosStraus.TypeIWindow

/-! Positive certificates for the 30 primes listed at the end of three_routes_1e11.txt.
The theorem certifies a hit by h = 6 for each row. It makes no assumption
about primality, the original scan's coverage, or minimality of h. -/
namespace ErdosStraus.LateProducts

-- Each row is (p, u, c, d, a). Its product index is h = u*c.
def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1411628761, 1, 1, 352907207, 67),
  (3311175169, 1, 1, 827793810, 71),
  (4312618489, 1, 2, 539077412, 807),
  (4494393121, 1, 2, 561799205, 519),
  (8005457881, 1, 1, 2001364487, 67),
  (8567919361, 1, 4, 535494975, 239),
  (9047402809, 1, 1, 2261852834, 8527),
  (15216334849, 2, 1, 1902041889, 263),
  (16931885881, 5, 1, 846594306, 239),
  (21113464849, 1, 1, 5278367310, 4391),
  (24403771681, 1, 1, 6100942931, 43),
  (24593163841, 2, 1, 3074145570, 719),
  (24810512281, 1, 1, 6202629002, 3727),
  (27646120441, 1, 4, 1727959959, 1238903),
  (33668984281, 1, 1, 8417246211, 563),
  (34232763601, 1, 1, 8558190957, 227),
  (37662465481, 1, 2, 4707812249, 32511),
  (39939789289, 6, 1, 1664157889, 47),
  (40354626841, 1, 1, 10088656721, 43),
  (41487941881, 1, 1, 10371985508, 151),
  (48067632649, 2, 1, 6008454122, 327),
  (51586428721, 1, 1, 12896607240, 239),
  (53673356881, 1, 1, 13418339745, 2099),
  (72559942009, 1, 1, 18139988495, 11971),
  (75210536041, 1, 1, 18802634037, 107),
  (78292283281, 1, 1, 19573070831, 43),
  (78798638689, 1, 4, 4924914942, 383),
  (79849066081, 1, 1, 19962287243, 82891),
  (82978666681, 1, 1, 20744666738, 271),
  (97919844961, 1, 1, 24479967263, 24091)]

def valid (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p,u,c,d,a) := row
  decide (0 < p ∧ 0 < u ∧ 0 < c ∧ 0 < d ∧ 0 < a ∧ a < p ∧
    4*(u*c*d) = p+a ∧ a ∣ p*u+c ∧ u*c ≤ 6)

theorem all_checked : rows.all valid = true := by decide +kernel

theorem all_solved {p u c d a : ℕ} (h : (p,u,c,d,a) ∈ rows) :
    Solvable p ∧ 0 < u*c ∧ u*c ≤ 6 ∧ ProductHit p (u*c) := by
  have chk := List.all_eq_true.mp all_checked _ h
  simp only [valid,decide_eq_true_eq] at chk
  obtain ⟨hp,hu,hc,hd,ha,ap,eq,dv,le⟩ := chk
  have hit : ProductHit p (u*c) := ⟨u,c,d,a,hu,hc,hd,ha,ap,eq,dv,Or.inr rfl⟩
  exact ⟨product_hit_sound hp hit,by positivity,le,hit⟩

theorem count : rows.length = 30 := by decide

#print axioms all_solved

end ErdosStraus.LateProducts
