# The ratio of baseline to target time against n at each read share (shares.pdf), from the sweep in ratios/.
# Usage: python3 shares.py <ratios dir> <out dir>
import csv, collections, statistics, sys
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt, matplotlib.ticker
R, OUT = sys.argv[1], sys.argv[2]
EX = [('provider_registry','ProviderRegistry'),('in_flight_requests','InFlightRequests'),('user_search','UserSearch'),
      ('informer_cache','InformerCache'),('entity_registry','EntityRegistry'),('window_store','WindowStore'),
      ('area_registry','AreaRegistry'),('marker_grid','MarkerGrid'),('fuzzy_search','FuzzySearch'),('delaying_queue','DelayingQueue')]
SH = [(5,'#c6dbf7'),(25,'#8fb8ec'),(50,'#2a78d6'),(75,'#1a4f96'),(95,'#0b2a52')]
INK, MUTED = '#0b0b0b', '#52514e'
plt.rcParams.update({'font.size': 8, 'axes.edgecolor': MUTED, 'xtick.color': MUTED, 'ytick.color': MUTED,
                     'axes.spines.top': False, 'axes.spines.right': False, 'pdf.fonttype': 42})
fig, axs = plt.subplots(2, 5, figsize=(7.2, 3.6))
for ax, (ex, name) in zip(axs.flat, EX):
    for sh, col in SH:
        s = collections.defaultdict(list)
        for r in csv.DictReader(open(f'{R}/{ex}_{sh}.csv')): s[(r['program'], int(r['n']))].append(float(r['ops_s']))
        x = sorted(n for (p, n) in s if p == 'target' and ('baseline', n) in s)
        ax.plot([n/1000 for n in x], [statistics.mean(s[('baseline', n)]) / statistics.mean(s[('target', n)]) for n in x],
                'o-', color=col, ms=1.5, lw=0.9)
    ax.set_yscale('log'); f = matplotlib.ticker.FuncFormatter(lambda v, _: f'{v:g}')
    ax.yaxis.set_major_formatter(f); ax.yaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
    ax.yaxis.set_major_locator(matplotlib.ticker.LogLocator(base=10, subs=(1, 2, 5))); ax.axhline(1, color=MUTED, lw=0.6, ls='--'); ax.set_xlim(left=0)
    ax.set_title(name, fontsize=7.5, color=INK); ax.tick_params(labelsize=6); ax.grid(color='#e4e3df', lw=0.4)
h = [plt.Line2D([], [], color=c, marker='o', ms=3, lw=1.2, label=f'{s}% reads') for s, c in SH]
fig.legend(handles=h, frameon=False, fontsize=7, loc='upper center', ncol=5, bbox_to_anchor=(0.5, 1.0))
fig.supxlabel('collection size n, thousands', fontsize=8); fig.supylabel('baseline time / target time (log)', fontsize=8)
fig.tight_layout(rect=(0.02, 0, 1, 0.94), h_pad=0.6)
fig.savefig(f'{OUT}/shares.pdf'); fig.savefig(f'{OUT}/shares.png', dpi=200)
