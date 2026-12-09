// MatchIt — a Dobble-style Time Trial matching game.
// Standalone: no build step, no dependencies.

const PRODUCT_IDS = [
  "milk", "curd", "ghee", "tomato", "spinach", "carrot", "lemon", "atta",
  "moong_dal", "salt", "noodles", "biscuits",
  "tea", "coffee", "bread", "jam", "oil", "chips", "ketchup", "onion", "potato",
  "banana", "apple", "butter", "paneer", "soap", "detergent", "dishwash",
  "sponge", "tissue", "toothpaste", "shampoo", "toothbrush",
  "egg", "mango", "orange", "cucumber", "cabbage", "ginger", "garlic",
  "turmeric", "chili_powder", "honey", "pickle", "papad", "chocolate",
  "ice_cream", "juice", "soft_drink", "water_bottle", "hand_wash", "matchbox", "bulb",
  "elephant", "lion", "giraffe", "zebra", "panda", "penguin", "owl", "fox",
  "rabbit", "turtle", "octopus", "flamingo", "koala", "hedgehog", "dolphin", "frog",
  "monkey", "peacock", "sloth", "narwhal", "red_panda", "snow_leopard", "parrot", "kangaroo",
  "polar_bear", "orca", "camel", "husky", "squirrel", "deer", "hippo", "rhino",
  "stegosaurus", "chameleon", "raccoon", "platypus", "eagle", "toucan", "crab", "seahorse",
  "yak", "llama", "meerkat", "lemur", "jellyfish", "otter", "bat", "iguana",
];

function labelFor(id) {
  return id.replace(/_/g, " ").replace(/\b\w/g, (c) => c.toUpperCase());
}

// ---------- Dobble deck math (projective-plane geometry) ----------

// GF(4) = {0, 1, α, α+1}. Addition is per-bit XOR (char 2); multiplication
// needs this explicit table since 4 isn't prime — plain mod-4 arithmetic
// has zero divisors and is NOT this field.
const GF4_MUL = [
  [0, 0, 0, 0],
  [0, 1, 2, 3],
  [0, 2, 3, 1],
  [0, 3, 1, 2],
];
const GF4 = { add: (a, b) => a ^ b, mul: (a, b) => GF4_MUL[a][b] };

function primeField(p) {
  return { add: (a, b) => (a + b) % p, mul: (a, b) => (a * b) % p };
}

function fieldFor(order) {
  return order === 4 ? GF4 : primeField(order);
}

// Requires order to be a prime or prime power this code knows a field for
// (2, 3, 4, 5, 7 — the ones the game actually uses). Order 6 in particular
// is impossible for ANY construction: no projective plane of order 6
// exists at all (Bruck-Ryser-Chowla theorem), so "7 symbols per card" can't
// be built by any means, not just this one.
function generateProjectivePlaneDeck(order) {
  const n = order;
  const field = fieldFor(n);
  const verticalInfinity = 0;
  const slopeInfinity = (m) => 1 + m;
  const affineStart = n + 1;
  const pointAt = (x, y) => affineStart + x * n + y;

  const deck = [];
  deck.push(Array.from({ length: n + 1 }, (_, i) => i));

  for (let m = 0; m < n; m++) {
    for (let c = 0; c < n; c++) {
      const line = [slopeInfinity(m)];
      for (let x = 0; x < n; x++) {
        const y = field.add(field.mul(m, x), c);
        line.push(pointAt(x, y));
      }
      deck.push(line);
    }
  }

  for (let c = 0; c < n; c++) {
    const line = [verticalInfinity];
    for (let y = 0; y < n; y++) line.push(pointAt(c, y));
    deck.push(line);
  }

  return deck;
}

function shuffle(items) {
  const arr = [...items];
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  return arr;
}

function buildDobbleDeck(symbolIds, order = 7) {
  const abstractDeck = generateProjectivePlaneDeck(order);
  const symbolCount = order * order + order + 1;
  const pool = shuffle(symbolIds).slice(0, symbolCount);
  const cards = abstractDeck.map((line) => line.map((point) => pool[point]));
  return shuffle(cards);
}

function findSharedSymbol(a, b) {
  const setB = new Set(b);
  const shared = a.filter((id) => setB.has(id));
  if (shared.length !== 1) throw new Error(`Expected exactly one shared symbol, found ${shared.length}`);
  return shared[0];
}

function createDeck(order) {
  return buildDobbleDeck(PRODUCT_IDS, order);
}

function buildRounds(deck) {
  const rounds = [];
  const totalRounds = Math.floor(deck.length / 2);
  for (let i = 0; i < totalRounds; i++) {
    const cardA = deck[2 * i];
    const cardB = deck[2 * i + 1];
    rounds.push({ index: i, cardA, cardB, sharedId: findSharedSymbol(cardA, cardB) });
  }
  return rounds;
}

// ---------- Scatter card layout (no overlap, varied size/rotation) ----------

function hashString(s) {
  let h = 2166136261;
  for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 16777619);
  }
  return h >>> 0;
}

function mulberry32(seed) {
  let a = seed;
  return function () {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const ICON_HALF_PCT = 13.2825;
const MAX_RADIUS_PCT = 44;
const MARGIN_PCT = 1.5;
const ATTEMPTS_PER_SCALE = 60;
const MIN_SCALE = 0.4;
const SCALE_STEP = 0.92;

function findSpot(rng, placed, radiusPct) {
  let best = { leftPct: 50, topPct: 50 };
  let bestClearance = -Infinity;
  const maxDist = Math.max(0, MAX_RADIUS_PCT - radiusPct);

  for (let attempt = 0; attempt < ATTEMPTS_PER_SCALE; attempt++) {
    const angle = rng() * Math.PI * 2;
    const dist = Math.sqrt(rng()) * maxDist;
    const leftPct = 50 + dist * Math.cos(angle);
    const topPct = 50 + dist * Math.sin(angle);

    let clearance = maxDist > 0 ? maxDist - dist + radiusPct : -Infinity;
    for (const p of placed) {
      const dx = leftPct - p.leftPct;
      const dy = topPct - p.topPct;
      const gap = Math.hypot(dx, dy) - (radiusPct + p.radiusPct) * MARGIN_PCT;
      clearance = Math.min(clearance, gap);
    }

    if (clearance > bestClearance) {
      bestClearance = clearance;
      best = { leftPct, topPct };
    }
    if (clearance > 0) break;
  }

  return { ...best, clearance: bestClearance };
}

function layoutCard(ids) {
  const rng = mulberry32(hashString(ids.join("|")));
  const placed = [];
  const slots = [];

  for (const id of ids) {
    let scale = 0.62 + rng() * 0.68;
    let spot = findSpot(rng, placed, ICON_HALF_PCT * scale);

    while (spot.clearance <= 0 && scale > MIN_SCALE) {
      scale *= SCALE_STEP;
      spot = findSpot(rng, placed, ICON_HALF_PCT * scale);
    }

    const radiusPct = ICON_HALF_PCT * scale;
    placed.push({ leftPct: spot.leftPct, topPct: spot.topPct, radiusPct });
    slots.push({ id, leftPct: spot.leftPct, topPct: spot.topPct, scale, rotateDeg: (rng() - 0.5) * 80 });
  }

  return slots;
}

// ---------- Save & Upgrades ----------

const SAVE_KEY = "matchit-spotduel-save-v1";
const DEFAULT_SAVE = {
  bestScore: 0,
  coins: 0,
  startTimeLevel: 0,
  symbolTierLevel: 0,
  fastestBonusLevel: 0,
  slowestBonusLevel: 0,
  tutorialSeen: false,
  upgradesTutorialSeen: false,
};

const BASE_TIME_SECONDS = 60; // 1 minute

// Symbols-per-card tiers. The projective-plane deck math only produces a
// valid "every two cards share exactly one symbol" deck when order =
// symbols-1 is a prime or prime power — 7 symbols/card (order 6) is
// skipped because no projective plane of order 6 exists at all (proven
// impossible, not just a limitation of this code).
const SYMBOL_TIERS = [8, 6, 5, 4, 3];
const SYMBOL_TIER_COSTS = [1000, 2000, 4000, 8000]; // cost to go from tier i to tier i+1

// Round-time floor so a near-instant round (or a 0ms edge case) can't send
// the bonus formulas toward infinity. Below real human reaction speed.
const BONUS_TIME_FLOOR_SECONDS = 0.3;

// Speed Bonus: fastest round earns round(factor / fastestSeconds) coins.
// Uncapped, +1 per level (10 -> 11 -> 12 -> ...), costing 50 more coins per
// level (50 -> 100 -> 150 -> ...), same shape as the Start Time upgrade.
const FASTEST_BONUS_BASE_FACTOR = 10;

// Consistency Bonus: slowest round earns round(factor / slowestSeconds)
// coins — a *bigger* reward the closer your worst round stayed to your best.
// Uncapped, +1 per level (100 -> 101 -> 102 -> ...), costing 10 more coins
// per level (10 -> 20 -> 30 -> ...), same shape as the Start Time upgrade.
const SLOWEST_BONUS_BASE_FACTOR = 100;

function loadSave() {
  try {
    const raw = localStorage.getItem(SAVE_KEY);
    return raw ? { ...DEFAULT_SAVE, ...JSON.parse(raw) } : { ...DEFAULT_SAVE };
  } catch {
    return { ...DEFAULT_SAVE };
  }
}

function persistSave(data) {
  try {
    localStorage.setItem(SAVE_KEY, JSON.stringify(data));
  } catch {
    // ignore
  }
}

function resetSave() {
  persistSave({ ...DEFAULT_SAVE });
}

function recordTimeTrialRun(score, bonusCoins = 0) {
  const data = loadSave();
  const isNewBest = score > data.bestScore;
  if (isNewBest) data.bestScore = score;
  const coinsEarned = score + bonusCoins;
  data.coins += coinsEarned;
  persistSave(data);
  return { isNewBest, coinsEarned };
}

function startTimeSeconds(save) {
  return BASE_TIME_SECONDS + save.startTimeLevel;
}

// Upgrading from (180 + level) to (181 + level) seconds costs exactly the
// new second count in coins — 180->181 costs 181, 181->182 costs 182, etc.
function startTimeUpgradeCost(save) {
  return startTimeSeconds(save) + 1;
}

function symbolsPerCard(save) {
  return SYMBOL_TIERS[save.symbolTierLevel];
}

function symbolTierUpgradeCost(save) {
  return SYMBOL_TIER_COSTS[save.symbolTierLevel] ?? null; // null once maxed
}

function buyStartTimeUpgrade() {
  const save = loadSave();
  const cost = startTimeUpgradeCost(save);
  if (save.coins < cost) return false;
  save.coins -= cost;
  save.startTimeLevel += 1;
  persistSave(save);
  return true;
}

function buySymbolTierUpgrade() {
  const save = loadSave();
  const cost = symbolTierUpgradeCost(save);
  if (cost === null || save.coins < cost) return false;
  save.coins -= cost;
  save.symbolTierLevel += 1;
  persistSave(save);
  return true;
}

function fastestBonusFactor(save) {
  return FASTEST_BONUS_BASE_FACTOR + save.fastestBonusLevel;
}

// Uncapped: level 0->1 costs 50, 1->2 costs 100, 2->3 costs 150, etc.
function fastestBonusUpgradeCost(save) {
  return (save.fastestBonusLevel + 1) * 50;
}

function buyFastestBonusUpgrade() {
  const save = loadSave();
  const cost = fastestBonusUpgradeCost(save);
  if (save.coins < cost) return false;
  save.coins -= cost;
  save.fastestBonusLevel += 1;
  persistSave(save);
  return true;
}

function slowestBonusFactor(save) {
  return SLOWEST_BONUS_BASE_FACTOR + save.slowestBonusLevel;
}

// Uncapped: level 0->1 costs 10, 1->2 costs 20, 2->3 costs 30, etc.
function slowestBonusUpgradeCost(save) {
  return (save.slowestBonusLevel + 1) * 10;
}

function buySlowestBonusUpgrade() {
  const save = loadSave();
  const cost = slowestBonusUpgradeCost(save);
  if (save.coins < cost) return false;
  save.coins -= cost;
  save.slowestBonusLevel += 1;
  persistSave(save);
  return true;
}

function formatCountdown(ms) {
  const total = Math.max(0, Math.ceil(ms / 1000));
  const minutes = Math.floor(total / 60);
  const seconds = total % 60;
  return `${minutes}:${seconds.toString().padStart(2, "0")}`;
}

// ---------- UI ----------

const homeScreen = document.getElementById("home-screen");
const timeTrialScreen = document.getElementById("timetrial-screen");
const resultsScreen = document.getElementById("results-screen");
const upgradesScreen = document.getElementById("upgrades-screen");

const bestScoreEl = document.getElementById("best-score");
const coinsEl = document.getElementById("coins");
const playBtn = document.getElementById("play-btn");
const upgradesBtn = document.getElementById("upgrades-btn");
const upgradesBackBtn = document.getElementById("upgrades-back-btn");
const howToPlayBtn = document.getElementById("how-to-play-btn");
const resetBtn = document.getElementById("reset-btn");
const tutorialOverlay = document.getElementById("tutorial-overlay");
const tutorialDoneBtn = document.getElementById("tutorial-done-btn");

const ttTimerEl = document.getElementById("tt-timer");
const ttScoreEl = document.getElementById("tt-score");
const ttCardAEl = document.getElementById("tt-card-a");
const ttCardBEl = document.getElementById("tt-card-b");
const quitBtn = document.getElementById("quit-btn");
const coachOverlay = document.getElementById("coach-overlay");
const coachTextEl = document.getElementById("coach-text");
const coachNextBtn = document.getElementById("coach-next-btn");
const playAreaEl = document.querySelector(".play-area");
const upgradeListEl = document.querySelector(".upgrade-list");

// The coach overlay is an absolutely-positioned bar, so without this it
// just floats on top of whatever's underneath — with full 8-symbol cards
// that meant the bottom of Card B (and the bottom upgrade rows) could sit
// right behind it. Reserve real space for it instead of overlapping.
function openCoachOverlay() {
  coachOverlay.classList.remove("hidden");
  const reservedPx = `${coachOverlay.offsetHeight + 16}px`;
  playAreaEl.style.paddingBottom = reservedPx;
  upgradeListEl.style.paddingBottom = reservedPx;
}

function closeCoachOverlay() {
  coachOverlay.classList.add("hidden");
  playAreaEl.style.paddingBottom = "";
  upgradeListEl.style.paddingBottom = "";
}

const resultTitleEl = document.getElementById("result-title");
const resultScoreEl = document.getElementById("result-score");
const resultBannerEl = document.getElementById("result-banner");
const resultBestEl = document.getElementById("result-best");
const resultCoinsEl = document.getElementById("result-coins");
const resultStatsEl = document.getElementById("result-stats");
const resultFastestEl = document.getElementById("result-fastest");
const resultSlowestEl = document.getElementById("result-slowest");
const resultFastestBonusEl = document.getElementById("result-fastest-bonus");
const resultSlowestBonusEl = document.getElementById("result-slowest-bonus");
const replayBtn = document.getElementById("replay-btn");
const homeBtn = document.getElementById("home-btn");

const upgradeTimeValueEl = document.getElementById("upgrade-time-value");
const upgradeTimeCostEl = document.getElementById("upgrade-time-cost");
const upgradeTimeBtn = document.getElementById("upgrade-time-btn");
const upgradeSymbolValueEl = document.getElementById("upgrade-symbol-value");
const upgradeSymbolCostEl = document.getElementById("upgrade-symbol-cost");
const upgradeSymbolBtn = document.getElementById("upgrade-symbol-btn");
const upgradeFastestBonusValueEl = document.getElementById("upgrade-fastest-bonus-value");
const upgradeFastestBonusCostEl = document.getElementById("upgrade-fastest-bonus-cost");
const upgradeFastestBonusBtn = document.getElementById("upgrade-fastest-bonus-btn");
const upgradeSlowestBonusValueEl = document.getElementById("upgrade-slowest-bonus-value");
const upgradeSlowestBonusCostEl = document.getElementById("upgrade-slowest-bonus-cost");
const upgradeSlowestBonusBtn = document.getElementById("upgrade-slowest-bonus-btn");
const upgradesCoinsEl = document.getElementById("upgrades-coins");

const SYMBOL_TIER_LABELS = ["Hard", "Medium", "Easy", "Very Easy", "Trivial"];

function showScreen(screen) {
  for (const el of [homeScreen, timeTrialScreen, resultsScreen, upgradesScreen]) el.classList.add("hidden");
  screen.classList.remove("hidden");
}

function refreshHome() {
  const save = loadSave();
  bestScoreEl.textContent = save.bestScore;
  coinsEl.textContent = save.coins;
}

function refreshUpgrades() {
  const save = loadSave();
  upgradesCoinsEl.textContent = save.coins;

  const timeCost = startTimeUpgradeCost(save);
  upgradeTimeValueEl.textContent = `${startTimeSeconds(save)}s`;
  upgradeTimeCostEl.textContent = `${timeCost} coins`;
  upgradeTimeBtn.disabled = save.coins < timeCost;

  const symbolCost = symbolTierUpgradeCost(save);
  upgradeSymbolValueEl.textContent = `${symbolsPerCard(save)} symbols (${SYMBOL_TIER_LABELS[save.symbolTierLevel]})`;
  if (symbolCost === null) {
    upgradeSymbolCostEl.textContent = "MAX";
    upgradeSymbolBtn.disabled = true;
  } else {
    upgradeSymbolCostEl.textContent = `${symbolCost} coins`;
    upgradeSymbolBtn.disabled = save.coins < symbolCost;
  }

  const fastestBonusCost = fastestBonusUpgradeCost(save);
  upgradeFastestBonusValueEl.textContent = `Factor ×${fastestBonusFactor(save)}`;
  upgradeFastestBonusCostEl.textContent = `${fastestBonusCost} coins`;
  upgradeFastestBonusBtn.disabled = save.coins < fastestBonusCost;

  const slowestBonusCost = slowestBonusUpgradeCost(save);
  upgradeSlowestBonusValueEl.textContent = `Factor ×${slowestBonusFactor(save)}`;
  upgradeSlowestBonusCostEl.textContent = `${slowestBonusCost} coins`;
  upgradeSlowestBonusBtn.disabled = save.coins < slowestBonusCost;
}

function renderCard(container, symbolIds, options) {
  const { interactive, highlightId, highlightKind, onTap } = options;
  container.innerHTML = "";
  const slots = layoutCard(symbolIds);

  for (const slot of slots) {
    const el = document.createElement(interactive ? "button" : "div");
    el.className = "symbol";
    if (slot.id === highlightId && highlightKind) el.classList.add(`symbol--${highlightKind}`);
    const diameterPct = ICON_HALF_PCT * slot.scale * 2;
    el.style.left = `${slot.leftPct}%`;
    el.style.top = `${slot.topPct}%`;
    el.style.width = `${diameterPct}%`;
    el.style.height = `${diameterPct}%`;
    el.style.transform = `translate(-50%, -50%) rotate(${slot.rotateDeg}deg)`;
    el.style.zIndex = String(Math.round(slot.scale * 100));

    const shape = TUTORIAL_SHAPES[slot.id];
    if (shape) {
      el.innerHTML = `<svg viewBox="0 0 100 100" aria-label="${shape.label}" style="width:92%;height:92%;">${shape.svg}</svg>`;
    } else {
      const img = document.createElement("img");
      img.src = `products/${slot.id}.png`;
      img.alt = labelFor(slot.id);
      img.draggable = false;
      img.style.width = "92%";
      img.style.height = "92%";
      el.appendChild(img);
    }

    if (interactive) {
      el.addEventListener("click", () => onTap(slot.id));
    }

    container.appendChild(el);
  }
}

// ---------- Interactive tutorial (first-time players only) ----------

// Plain geometric shapes instead of real product icons — a practice round
// using real groceries/animals could read as "part of the real symbol
// pool." Rendered through the same renderCard()/layoutCard() the real game
// uses (renderCard checks TUTORIAL_SHAPES before falling back to a product
// photo), so the practice cards scatter, size, and rotate exactly like a
// real round. Deliberately using the 4-symbols/card ("Very Easy") tier
// rather than the default 8 ("Hard") — same authentic rendering, but
// calmer and less visually cluttered for someone seeing this for the
// first time. More shapes than any one round needs are defined below so
// future rounds have room to vary without reusing the same set.
const TUTORIAL_SHAPES = {
  circle: { label: "Circle", svg: '<circle cx="50" cy="50" r="38" fill="#4fc3c0" stroke="#1f6e6c" stroke-width="6"/>' },
  square: { label: "Square", svg: '<rect x="16" y="16" width="68" height="68" rx="12" fill="#ff8a65" stroke="#b1410e" stroke-width="6"/>' },
  triangle: { label: "Triangle", svg: '<polygon points="50,14 86,82 14,82" fill="#ffd54f" stroke="#b8860b" stroke-width="6" stroke-linejoin="round"/>' },
  star: { label: "Star", svg: '<path d="M50,10 61,38 92,38 67,57 77,88 50,69 23,88 33,57 8,38 39,38Z" fill="#ba68c8" stroke="#6a1b7a" stroke-width="5" stroke-linejoin="round"/>' },
  heart: { label: "Heart", svg: '<path d="M50,85 C20,60 8,40 20,24 C30,10 48,14 50,32 C52,14 70,10 80,24 C92,40 80,60 50,85Z" fill="#f06292" stroke="#ad1457" stroke-width="5" stroke-linejoin="round"/>' },
  diamond: { label: "Diamond", svg: '<polygon points="50,8 92,50 50,92 8,50" fill="#5c7cfa" stroke="#2a3eb1" stroke-width="6" stroke-linejoin="round"/>' },
  hexagon: { label: "Hexagon", svg: '<polygon points="50,6 90,28 90,72 50,94 10,72 10,28" fill="#51cf66" stroke="#2b8a3e" stroke-width="6" stroke-linejoin="round"/>' },
  pentagon: { label: "Pentagon", svg: '<polygon points="50,6 94,38 77,90 23,90 6,38" fill="#c08552" stroke="#7a4a24" stroke-width="6" stroke-linejoin="round"/>' },
  crescent: { label: "Crescent", svg: '<path d="M50,8 C72,8 90,26 90,50 C90,74 72,92 50,92 C64,80 72,66 72,50 C72,34 64,20 50,8 Z" fill="#7c6fe0" stroke="#4a3f9e" stroke-width="5" stroke-linejoin="round"/>' },
  bolt: { label: "Bolt", svg: '<path d="M58,6 L24,56 H46 L40,94 L80,42 H54 Z" fill="#fa5252" stroke="#9e1a1a" stroke-width="5" stroke-linejoin="round"/>' },
  plus: { label: "Plus", svg: '<polygon points="40,10 60,10 60,40 90,40 90,60 60,60 60,90 40,90 40,60 10,60 10,40 40,40" fill="#15aabf" stroke="#0b6478" stroke-width="5" stroke-linejoin="round"/>' },
  arrow: { label: "Arrow", svg: '<polygon points="10,40 55,40 55,15 92,50 55,85 55,60 10,60" fill="#e64980" stroke="#8a1f4d" stroke-width="5" stroke-linejoin="round"/>' },
  cloud: { label: "Cloud", svg: '<path d="M25,65 a18,18 0 1,1 6,-35 a22,22 0 0,1 42,-2 a16,16 0 1,1 4,37 Z" fill="#a5d8ff" stroke="#1864ab" stroke-width="5" stroke-linejoin="round"/>' },
  drop: { label: "Drop", svg: '<path d="M50,8 C72,36 82,54 82,68 a32,32 0 1,1 -64,0 C18,54 28,36 50,8 Z" fill="#0ca678" stroke="#055a44" stroke-width="5" stroke-linejoin="round"/>' },
  ring: { label: "Ring", svg: '<circle cx="50" cy="50" r="40" fill="#f2b93a" stroke="#a9791a" stroke-width="6"/><circle cx="50" cy="50" r="17" fill="#ffffff"/>' },
};

const TUTORIAL_ROUND_1 = {
  cardA: ["circle", "square", "diamond", "star"],
  cardB: ["triangle", "heart", "hexagon", "star"],
  sharedId: "star",
};
const TUTORIAL_ROUND_2 = {
  cardA: ["heart", "pentagon", "cloud", "bolt"],
  cardB: ["crescent", "plus", "arrow", "bolt"],
  sharedId: "bolt",
};

function showCoachRing(cardIds, targetId) {
  removeCoachRing();
  const slot = layoutCard(cardIds).find((s) => s.id === targetId);
  if (!slot) return;
  const ring = document.createElement("div");
  ring.className = "coach-ring";
  const diameterPct = ICON_HALF_PCT * slot.scale * 2 * 1.35;
  ring.style.left = `${slot.leftPct}%`;
  ring.style.top = `${slot.topPct}%`;
  ring.style.width = `${diameterPct}%`;
  ring.style.height = `${diameterPct}%`;
  ttCardBEl.appendChild(ring);
}

function removeCoachRing() {
  const existing = ttCardBEl.querySelector(".coach-ring");
  if (existing) existing.remove();
}

const COACH_INTRO_STEPS = [
  "Every round shows two cards like these.",
  "They always share exactly one matching symbol — the same icon appears on both cards.",
];

// Tutorial phase machine: "intro" (text steps) -> "round1" (guided, ring on)
// -> "round2" (practice, deliberately bait a wrong tap to demo the penalty)
// -> "ready" (final confirmation before the real run starts).
let tutorialPhase = "intro";
let tutorialStep = 0;
let tutorialRound2DemoShown = false;
let inTutorial = false;

function startInteractiveTutorial() {
  inTutorial = true;
  tutorialPhase = "intro";
  tutorialStep = 0;
  tutorialRound2DemoShown = false;
  showScreen(timeTrialScreen);
  ttScoreEl.textContent = "Tutorial";
  ttTimerEl.textContent = "";
  ttTimerEl.classList.remove("timer--warn");
  renderCard(ttCardAEl, TUTORIAL_ROUND_1.cardA, { interactive: false, highlightId: null, highlightKind: null });
  renderCard(ttCardBEl, TUTORIAL_ROUND_1.cardB, { interactive: false, highlightId: null, highlightKind: null });
  showCoachStep();
}

function showCoachStep() {
  openCoachOverlay();

  if (tutorialPhase === "intro") {
    coachTextEl.textContent = COACH_INTRO_STEPS[tutorialStep];
    coachNextBtn.textContent = "Next";
    coachNextBtn.classList.remove("hidden");
    return;
  }

  if (tutorialPhase === "round1") {
    coachTextEl.textContent = "Find it, then tap it here on Card B.";
    coachNextBtn.classList.add("hidden");
    renderCard(ttCardBEl, TUTORIAL_ROUND_1.cardB, {
      interactive: true,
      highlightId: null,
      highlightKind: null,
      onTap: handleRound1Tap,
    });
    showCoachRing(TUTORIAL_ROUND_1.cardB, TUTORIAL_ROUND_1.sharedId);
    return;
  }

  if (tutorialPhase === "round2") {
    coachTextEl.textContent = "Now try this one — this time, tap a WRONG symbol on purpose so you can see what happens.";
    coachNextBtn.classList.add("hidden");
    renderCard(ttCardBEl, TUTORIAL_ROUND_2.cardB, {
      interactive: true,
      highlightId: null,
      highlightKind: null,
      onTap: handleRound2Tap,
    });
    return;
  }

  coachTextEl.textContent = "Perfect! Ready to start your real run?";
  coachNextBtn.textContent = "Start Playing!";
  coachNextBtn.classList.remove("hidden");
}

function handleRound1Tap(id) {
  if (id === TUTORIAL_ROUND_1.sharedId) {
    removeCoachRing();
    renderCard(ttCardAEl, TUTORIAL_ROUND_1.cardA, { interactive: false, highlightId: id, highlightKind: "correct" });
    renderCard(ttCardBEl, TUTORIAL_ROUND_1.cardB, { interactive: false, highlightId: id, highlightKind: "correct" });
    ttScoreEl.textContent = "Score: 1";
    coachTextEl.textContent = "Nice! Matches like that earn a coin and load the next round instantly.";

    window.setTimeout(() => {
      ttScoreEl.textContent = "Tutorial";
      tutorialPhase = "round2";
      renderCard(ttCardAEl, TUTORIAL_ROUND_2.cardA, { interactive: false, highlightId: null, highlightKind: null });
      showCoachStep();
    }, 1000);
    return;
  }

  coachTextEl.textContent = "Not quite — look for the one that's on both cards.";
  renderCard(ttCardBEl, TUTORIAL_ROUND_1.cardB, {
    interactive: true,
    highlightId: id,
    highlightKind: "missed",
    onTap: handleRound1Tap,
  });
  showCoachRing(TUTORIAL_ROUND_1.cardB, TUTORIAL_ROUND_1.sharedId);
}

function handleRound2Tap(id) {
  if (id === TUTORIAL_ROUND_2.sharedId) {
    removeCoachRing();
    renderCard(ttCardAEl, TUTORIAL_ROUND_2.cardA, { interactive: false, highlightId: id, highlightKind: "correct" });
    renderCard(ttCardBEl, TUTORIAL_ROUND_2.cardB, { interactive: false, highlightId: id, highlightKind: "correct" });
    tutorialPhase = "ready";
    coachTextEl.textContent = tutorialRound2DemoShown
      ? "Perfect! Ready to start your real run?"
      : "Nice, you found it already! (Just know: wrong taps cost 20 seconds in the real game.)";
    showCoachStep();
    return;
  }

  renderCard(ttCardBEl, TUTORIAL_ROUND_2.cardB, {
    interactive: true,
    highlightId: id,
    highlightKind: "missed",
    onTap: handleRound2Tap,
  });

  if (!tutorialRound2DemoShown) {
    tutorialRound2DemoShown = true;
    ttTimerEl.textContent = "0:20";
    coachTextEl.textContent = "That's the penalty — watch the clock.";
    window.setTimeout(() => {
      ttTimerEl.textContent = "0:00";
      ttTimerEl.classList.add("timer--warn");
      coachTextEl.textContent = "−20 seconds! The real match stays hidden too, so look before you tap.";
      window.setTimeout(() => {
        ttTimerEl.textContent = "";
        ttTimerEl.classList.remove("timer--warn");
        showCoachRing(TUTORIAL_ROUND_2.cardB, TUTORIAL_ROUND_2.sharedId);
      }, 1200);
    }, 500);
  } else {
    coachTextEl.textContent = "Not quite — try again.";
    showCoachRing(TUTORIAL_ROUND_2.cardB, TUTORIAL_ROUND_2.sharedId);
  }
}

function finishTutorial() {
  inTutorial = false;
  const save = loadSave();
  save.tutorialSeen = true;
  persistSave(save);
  closeCoachOverlay();
  removeCoachRing();
  startTimeTrial();
}

// ---------- Upgrades guided tour (first-time players only) ----------

const UPGRADES_TOUR_STEPS = [
  { el: () => upgradeTimeBtn.closest(".upgrade-row"), text: "⏱ Start Time — spend coins to add extra starting seconds to every run." },
  { el: () => upgradeSymbolBtn.closest(".upgrade-row"), text: "🔍 Card Difficulty — fewer symbols per card makes matches easier (and faster) to find." },
  { el: () => upgradeFastestBonusBtn.closest(".upgrade-row"), text: "⚡ Speed Bonus — the faster your best round each run, the more bonus coins you earn." },
  { el: () => upgradeSlowestBonusBtn.closest(".upgrade-row"), text: "🐢 Consistency Bonus — keeping your worst round quick earns bonus coins too." },
];

let upgradesTourStep = 0;
let inUpgradesTour = false;

function startUpgradesTour() {
  inUpgradesTour = true;
  upgradesTourStep = 0;
  showUpgradesTourStep();
}

function showUpgradesTourStep() {
  openCoachOverlay();
  coachNextBtn.classList.remove("hidden");

  if (upgradesTourStep < UPGRADES_TOUR_STEPS.length) {
    const step = UPGRADES_TOUR_STEPS[upgradesTourStep];
    highlightUpgradeRow(step.el());
    coachTextEl.textContent = step.text;
    coachNextBtn.textContent = "Next";
    return;
  }

  removeUpgradeHighlight();
  coachTextEl.textContent = "That's every upgrade — spend your coins wisely!";
  coachNextBtn.textContent = "Got it!";
}

function highlightUpgradeRow(rowEl) {
  removeUpgradeHighlight();
  const rowRect = rowEl.getBoundingClientRect();
  const parentRect = upgradesScreen.getBoundingClientRect();
  const box = document.createElement("div");
  box.className = "coach-box-highlight";
  box.style.left = `${rowRect.left - parentRect.left - 4}px`;
  box.style.top = `${rowRect.top - parentRect.top - 4}px`;
  box.style.width = `${rowRect.width + 8}px`;
  box.style.height = `${rowRect.height + 8}px`;
  upgradesScreen.appendChild(box);
}

function removeUpgradeHighlight() {
  const existing = upgradesScreen.querySelector(".coach-box-highlight");
  if (existing) existing.remove();
}

function finishUpgradesTour() {
  inUpgradesTour = false;
  const save = loadSave();
  save.upgradesTutorialSeen = true;
  persistSave(save);
  closeCoachOverlay();
  removeUpgradeHighlight();
}

// ---------- Time Trial (how many can you solve before time runs out?) ----------

const LOW_TIME_WARN_MS = 10000;

let ttOrder = 7;
let ttRounds = [];
let ttRoundIndex = 0;
let ttScore = 0;
let ttAnswered = false;
let ttEndMs = 0;
let ttTickIntervalId = null;
let ttAdvanceTimeoutId = null;
let ttRetryTimeoutId = null;
let ttRoundStartMs = 0;
let ttRoundTimes = [];

function clearTimeTrialTimers() {
  if (ttTickIntervalId !== null) {
    window.clearInterval(ttTickIntervalId);
    ttTickIntervalId = null;
  }
  if (ttAdvanceTimeoutId !== null) {
    window.clearTimeout(ttAdvanceTimeoutId);
    ttAdvanceTimeoutId = null;
  }
  if (ttRetryTimeoutId !== null) {
    window.clearTimeout(ttRetryTimeoutId);
    ttRetryTimeoutId = null;
  }
}

function endTimeTrial() {
  clearTimeTrialTimers();

  const save = loadSave();
  let fastestBonus = 0;
  let slowestBonus = 0;
  if (ttRoundTimes.length > 0) {
    const fastest = Math.min(...ttRoundTimes);
    const slowest = Math.max(...ttRoundTimes);
    fastestBonus = Math.round(fastestBonusFactor(save) / Math.max(fastest, BONUS_TIME_FLOOR_SECONDS));
    slowestBonus = Math.round(slowestBonusFactor(save) / Math.max(slowest, BONUS_TIME_FLOOR_SECONDS));
    resultFastestEl.textContent = `${fastest.toFixed(1)}s`;
    resultSlowestEl.textContent = `${slowest.toFixed(1)}s`;
    resultFastestBonusEl.textContent = fastestBonus > 0 ? `+${fastestBonus} coins` : "";
    resultSlowestBonusEl.textContent = slowestBonus > 0 ? `+${slowestBonus} coins` : "";
  }
  resultStatsEl.classList.toggle("hidden", ttRoundTimes.length === 0);

  const { isNewBest, coinsEarned } = recordTimeTrialRun(ttScore, fastestBonus + slowestBonus);
  resultTitleEl.textContent = "Time's Up!";
  resultScoreEl.textContent = String(ttScore);
  resultBannerEl.textContent = ttScore === 1 ? "1 match solved" : `${ttScore} matches solved`;
  resultCoinsEl.textContent = `🪙 +${coinsEarned} coins`;
  resultBestEl.textContent = "🏆 New best score!";
  resultBestEl.classList.toggle("hidden", !isNewBest);

  showScreen(resultsScreen);
}

function quitTimeTrial() {
  clearTimeTrialTimers();
  recordTimeTrialRun(ttScore);
  refreshHome();
  showScreen(homeScreen);
}

function currentRound() {
  if (ttRoundIndex >= ttRounds.length) {
    // Deck exhausted before time ran out — shuffle a fresh one and keep going.
    ttRounds = buildRounds(createDeck(ttOrder));
    ttRoundIndex = 0;
  }
  return ttRounds[ttRoundIndex];
}

function beginTimeTrialRound() {
  if (performance.now() >= ttEndMs) return;
  const round = currentRound();
  ttAnswered = false;
  ttRoundStartMs = performance.now();
  renderCard(ttCardAEl, round.cardA, { interactive: false, highlightId: null, highlightKind: null });
  renderCard(ttCardBEl, round.cardB, {
    interactive: true,
    highlightId: null,
    highlightKind: null,
    onTap: (productId) => handleTimeTrialTap(productId),
  });
}

const WRONG_TAP_PENALTY_MS = 20000;

function resolveTimeTrialRound(isCorrect, tappedId) {
  const round = ttRounds[ttRoundIndex];

  if (!isCorrect) {
    // Wrong tap: never reveal the real match — only flash the symbol they
    // tapped — and dock 20 seconds. Let them keep trying the same round.
    renderCard(ttCardAEl, round.cardA, { interactive: false, highlightId: null, highlightKind: null });
    renderCard(ttCardBEl, round.cardB, { interactive: false, highlightId: tappedId, highlightKind: "missed" });

    ttEndMs -= WRONG_TAP_PENALTY_MS;
    const remainingNow = ttEndMs - performance.now();
    if (remainingNow <= 0) {
      ttTimerEl.textContent = "0:00";
      endTimeTrial();
      return;
    }
    ttTimerEl.textContent = formatCountdown(remainingNow);
    ttTimerEl.classList.toggle("timer--warn", remainingNow <= LOW_TIME_WARN_MS);

    ttRetryTimeoutId = window.setTimeout(() => {
      if (performance.now() >= ttEndMs) return;
      ttAnswered = false;
      renderCard(ttCardAEl, round.cardA, { interactive: false, highlightId: null, highlightKind: null });
      renderCard(ttCardBEl, round.cardB, {
        interactive: true,
        highlightId: null,
        highlightKind: null,
        onTap: (productId) => handleTimeTrialTap(productId),
      });
    }, 350);
    return;
  }

  renderCard(ttCardAEl, round.cardA, { interactive: false, highlightId: round.sharedId, highlightKind: "correct" });
  renderCard(ttCardBEl, round.cardB, { interactive: false, highlightId: round.sharedId, highlightKind: "correct" });

  ttRoundTimes.push((performance.now() - ttRoundStartMs) / 1000);
  ttScore += 1;
  ttScoreEl.textContent = `Score: ${ttScore}`;
  ttRoundIndex += 1;

  ttAdvanceTimeoutId = window.setTimeout(() => {
    beginTimeTrialRound();
  }, 180);
}

function handleTimeTrialTap(productId) {
  if (ttAnswered) return;
  const round = ttRounds[ttRoundIndex];
  const isCorrect = productId === round.sharedId;
  if (isCorrect) ttAnswered = true;
  resolveTimeTrialRound(isCorrect, productId);
}

function startTimeTrial() {
  clearTimeTrialTimers();
  const save = loadSave();
  ttOrder = symbolsPerCard(save) - 1;
  const timeLimitMs = startTimeSeconds(save) * 1000;
  ttRounds = buildRounds(createDeck(ttOrder));
  ttRoundIndex = 0;
  ttScore = 0;
  ttRoundTimes = [];
  ttScoreEl.textContent = "Score: 0";
  ttEndMs = performance.now() + timeLimitMs;
  ttTimerEl.textContent = formatCountdown(timeLimitMs);
  ttTimerEl.classList.remove("timer--warn");

  ttTickIntervalId = window.setInterval(() => {
    const remaining = ttEndMs - performance.now();
    if (remaining <= 0) {
      ttTimerEl.textContent = "0:00";
      endTimeTrial();
      return;
    }
    ttTimerEl.textContent = formatCountdown(remaining);
    ttTimerEl.classList.toggle("timer--warn", remaining <= LOW_TIME_WARN_MS);
  }, 100);

  showScreen(timeTrialScreen);
  beginTimeTrialRound();
}

playBtn.addEventListener("click", () => {
  if (loadSave().tutorialSeen) {
    startTimeTrial();
  } else {
    startInteractiveTutorial();
  }
});
coachNextBtn.addEventListener("click", () => {
  if (inUpgradesTour) {
    if (upgradesTourStep >= UPGRADES_TOUR_STEPS.length) {
      finishUpgradesTour();
      return;
    }
    upgradesTourStep += 1;
    showUpgradesTourStep();
    return;
  }

  if (inTutorial) {
    if (tutorialPhase === "ready") {
      finishTutorial();
      return;
    }
    if (tutorialPhase === "intro") {
      tutorialStep += 1;
      if (tutorialStep >= COACH_INTRO_STEPS.length) {
        tutorialPhase = "round1";
        tutorialStep = 0;
      }
      showCoachStep();
    }
  }
});
upgradesBtn.addEventListener("click", () => {
  refreshUpgrades();
  showScreen(upgradesScreen);
  if (!loadSave().upgradesTutorialSeen) startUpgradesTour();
});
upgradesBackBtn.addEventListener("click", () => {
  if (inUpgradesTour) finishUpgradesTour();
  refreshHome();
  showScreen(homeScreen);
});
upgradeTimeBtn.addEventListener("click", () => {
  if (buyStartTimeUpgrade()) refreshUpgrades();
});
upgradeSymbolBtn.addEventListener("click", () => {
  if (buySymbolTierUpgrade()) refreshUpgrades();
});
upgradeFastestBonusBtn.addEventListener("click", () => {
  if (buyFastestBonusUpgrade()) refreshUpgrades();
});
upgradeSlowestBonusBtn.addEventListener("click", () => {
  if (buySlowestBonusUpgrade()) refreshUpgrades();
});
howToPlayBtn.addEventListener("click", () => tutorialOverlay.classList.remove("hidden"));
resetBtn.addEventListener("click", () => {
  resetSave();
  refreshHome();
});
tutorialDoneBtn.addEventListener("click", () => tutorialOverlay.classList.add("hidden"));
replayBtn.addEventListener("click", startTimeTrial);
quitBtn.addEventListener("click", () => {
  if (inTutorial) {
    inTutorial = false;
    closeCoachOverlay();
    removeCoachRing();
    const save = loadSave();
    save.tutorialSeen = true;
    persistSave(save);
    refreshHome();
    showScreen(homeScreen);
    return;
  }
  quitTimeTrial();
});
homeBtn.addEventListener("click", () => {
  refreshHome();
  showScreen(homeScreen);
});

function preloadProductImages() {
  for (const id of PRODUCT_IDS) {
    const img = new Image();
    img.src = `products/${id}.png`;
  }
}

refreshHome();
showScreen(homeScreen);
preloadProductImages();
