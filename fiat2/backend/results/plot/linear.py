# Time per op of target and baseline against n (linear.pdf), and their ratio (linear_ratio.pdf), from the main run.
# Usage: python3 linear.py <results dir> <out dir> [number of sizes, default 12]
import csv, collections, statistics, sys
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
R = sys.argv[1]; OUT = sys.argv[2]; K = sys.argv[3] if len(sys.argv) > 3 else '12'
EX = [('provider_registry','ProviderRegistry'),('in_flight_requests','InFlightRequests'),('user_search','UserSearch'),
      ('informer_cache','InformerCache'),('entity_registry','EntityRegistry'),('window_store','WindowStore'),
      ('area_registry','AreaRegistry'),('marker_grid','MarkerGrid'),('fuzzy_search','FuzzySearch'),('delaying_queue','DelayingQueue')]
BLUE, ORANGE, INK, MUTED = '#2a78d6', '#eb6834', '#0b0b0b', '#52514e'
plt.rcParams.update({'font.size': 8, 'axes.edgecolor': MUTED, 'axes.labelcolor': INK, 'xtick.color': MUTED,
                     'ytick.color': MUTED, 'axes.spines.top': False, 'axes.spines.right': False, 'pdf.fonttype': 42})
def load(ex):
    s = collections.defaultdict(list)
    for r in csv.DictReader(open(f'{R}/{ex}.csv')):
        s[(r['program'], int(r['n']))].append(float(r['ops_s']) / int(r['m']) * 1e6)
    return s
def ns(s, p): return sorted(n for (q, n) in s if q == p)

# Time per op against n, linear axes, with ±1 sd
fig, axs = plt.subplots(2, 5, figsize=(7.2, 3.7))
for ax, (ex, name) in zip(axs.flat, EX):
    s = load(ex)
    for p, col, mk in (('baseline', ORANGE, 's'), ('target', BLUE, 'o')):
        x = ns(s, p); y = [statistics.mean(s[(p, n)]) for n in x]
        e = [statistics.stdev(s[(p, n)]) if len(s[(p, n)]) > 1 else 0 for n in x]
        ax.errorbar([n / 1000 for n in x], y, yerr=e, fmt=mk + '-', color=col, ms=1.8, lw=0.9, elinewidth=0.6, capsize=1)
    ax.set_ylim(bottom=0); ax.set_xlim(left=0); ax.set_title(name, fontsize=7.5, color=INK)
    ax.tick_params(labelsize=6); ax.grid(color='#e4e3df', lw=0.4)
h = [plt.Line2D([], [], color=c, marker=m, ms=3, lw=1.2, label=l) for c, m, l in ((ORANGE, 's', 'baseline'), (BLUE, 'o', 'target'))]
fig.legend(handles=h, frameon=False, fontsize=7, loc='upper center', ncol=2, bbox_to_anchor=(0.5, 1.0))
fig.supxlabel('collection size n, thousands (50% reads, ' + K + ' evenly spaced sizes); bars: ±1 standard deviation over samples', fontsize=8)
fig.supylabel('µs per operation', fontsize=8)
fig.tight_layout(rect=(0.02, 0, 1, 0.95), h_pad=0.6)
fig.savefig(f'{OUT}/linear.pdf'); fig.savefig(f'{OUT}/linear.png', dpi=200)

# Ratio baseline / target against n, linear axes
fig, axs = plt.subplots(2, 5, figsize=(7.2, 3.5))
for ax, (ex, name) in zip(axs.flat, EX):
    s = load(ex)
    x = [n for n in ns(s, 'target') if ('baseline', n) in s]
    ax.plot([n / 1000 for n in x], [statistics.mean(s[('baseline', n)]) / statistics.mean(s[('target', n)]) for n in x],
            'o-', color=INK, ms=1.8, lw=0.9)
    ax.set_ylim(bottom=0); ax.set_xlim(left=0); ax.axhline(1, color=MUTED, lw=0.6, ls='--')
    ax.set_title(name, fontsize=7.5, color=INK); ax.tick_params(labelsize=6); ax.grid(color='#e4e3df', lw=0.4)
fig.supxlabel('collection size n, thousands (50% reads)', fontsize=8)
fig.supylabel('baseline time / target time', fontsize=8)
fig.tight_layout(rect=(0.02, 0, 1, 1), h_pad=0.6)
fig.savefig(f'{OUT}/linear_ratio.pdf'); fig.savefig(f'{OUT}/linear_ratio.png', dpi=200)
